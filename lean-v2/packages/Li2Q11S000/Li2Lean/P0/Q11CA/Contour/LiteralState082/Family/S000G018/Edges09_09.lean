/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G018.Coordinates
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
def q11EdgeS000G018082F00U : Rat := ((23251763496750564429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082F00LogArgument : Rat := ((540712087945749077443799914530080096041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082F00AtanArgument : Rat := ((23251763496750564429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082F00U_exact : q11EdgeS000G018082X + frequencyEdge 0 = q11EdgeS000G018082F00U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 2 + (1 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (23251763496750564429 : Int) * 8001610911236605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G018082X + frequencyEdge 0) = N3.frac (23251763496750564429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082F00U = N3.frac (23251763496750564429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23251763496750564429 : Int) * 8001610911236605000 = (23251763496750564429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X + frequencyEdge 0) = q11EdgeS000G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082F00LogArgument_exact : q11EdgeS000G018082F00U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082F00LogArgument := by
  have hBridge1 : q11EdgeS000G018082F00U = N3.frac (23251763496750564429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23251763496750564429 : Int) * (23251763496750564429 : Int) * (64025777174820692220250291926025000000 : Int) = (540644505708822035199799914530080096041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082F00U * q11EdgeS000G018082F00U) = N3.frac (540644505708822035199799914530080096041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00U ^ 2) = (q11EdgeS000G018082F00U * q11EdgeS000G018082F00U) := pow_two q11EdgeS000G018082F00U
  have hBridge8 : (q11EdgeS000G018082F00U ^ 2) = N3.frac (540644505708822035199799914530080096041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((540644505708822035199799914530080096041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082F00U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082F00LogArgument = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 = (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082F00U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082F00AtanArgument_exact : q11EdgeS000G018082F00U / q11EdgeS000G018082Y = q11EdgeS000G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G018082F00U = N3.frac (23251763496750564429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23251763496750564429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (23251763496750564429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082F00U / q11EdgeS000G018082Y) = N3.frac (23251763496750564429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082F00AtanArgument = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23251763496750564429 : Int) * 259965838000000000 = (23251763496750564429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082F00U / q11EdgeS000G018082Y) = q11EdgeS000G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082F00LogK : Int := 3
def q11EdgeS000G018082F00LogDown : Rat := ((580351436375 : Rat) / 549755813888)
def q11EdgeS000G018082F00LogUp : Rat := ((1160702872751 : Rat) / 1099511627776)
def q11EdgeS000G018082F00LogY : Rat := ((30595622487 : Rat) / 1130107250263)
theorem q11EdgeS000G018082F00LogK_exact : logRed q11EdgeS000G018082F00LogArgument = q11EdgeS000G018082F00LogK := by
  have hBridge1 : q11EdgeS000G018082F00LogArgument = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22806516832673599923976475032919881561 : Int) * 540712087945749077443799914530080096041 + (-192606163946956416504089846222978456769 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082F00LogArgument.num = (540712087945749077443799914530080096041 : Int) ∧ q11EdgeS000G018082F00LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (22806516832673599923976475032919881561) (-192606163946956416504089846222978456769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 540712087945749077443799914530080096041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (540712087945749077443799914530080096041 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 540712087945749077443799914530080096041 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (512206217398565537762002335408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540712087945749077443799914530080096041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082F00LogArgument / pow2z (3 : Int)) = N3.frac (540712087945749077443799914530080096041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (512206217398565537762002335408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512206217398565537762002335408199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (540712087945749077443799914530080096041 : Int) * 3 ≤ (4 : Int) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426688605757014918716609598042559711877 rfl
  have hBridge42 : (q11EdgeS000G018082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (512206217398565537762002335408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512206217398565537762002335408199999999 rfl
  have hInt45 : (2 : Int) * 512206217398565537762002335408200000000 ≤ (540712087945749077443799914530080096041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597723829040116156807395072773840288123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 540712087945749077443799914530080096041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G018082F00LogDown_exact : rdn (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK) = q11EdgeS000G018082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogArgument = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512206217398565537762002335408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540712087945749077443799914530080096041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK) = N3.frac (540712087945749077443799914530080096041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512206217398565537762002335408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160702872750 : Int) * 512206217398565537762002335408200000000 ≤ (540712087945749077443799914530080096041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464184710378012683311256607148323234816 rfl
  have hInt18 : (540712087945749077443799914530080096041 : Int) * 1099511627776 < ((1160702872750 : Int)+1) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48021507020552854450745728259876765183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK)) = N3.frac (1160702872750) 1099511627776 := root129_rdn_cert (1160702872750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F00LogDown = N3.frac (580351436375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160702872750 : Int) * 549755813888 = (580351436375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK)) = q11EdgeS000G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F00LogUp_exact : rup (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK) = q11EdgeS000G018082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogArgument = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512206217398565537762002335408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540712087945749077443799914530080096041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (540712087945749077443799914530080096041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK) = N3.frac (540712087945749077443799914530080096041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512206217398565537762002335408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160702872751 : Int)-1) * 512206217398565537762002335408200000000 < (540712087945749077443799914530080096041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464184710378012683311256607148323234815 rfl
  have hInt18 : (540712087945749077443799914530080096041 : Int) * 1099511627776 ≤ (1160702872751 : Int) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48021507020552854450745728259876765184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK)) = N3.frac (1160702872751) 1099511627776 := root129_rup_cert (1160702872751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F00LogUp = N3.frac (1160702872751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160702872751 : Int) * 1099511627776 = (1160702872751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082F00LogArgument / pow2z q11EdgeS000G018082F00LogK)) = q11EdgeS000G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F00LogY_exact : logCoordinate q11EdgeS000G018082F00LogDown = q11EdgeS000G018082F00LogY := by
  have hBridge1 : q11EdgeS000G018082F00LogDown = N3.frac (580351436375) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580351436375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30595622487 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082F00LogDown - (1 : Rat)) = N3.frac (30595622487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580351436375 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130107250263 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082F00LogDown + (1 : Rat)) = N3.frac (1130107250263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30595622487 : Int) * 549755813888 * (1130107250263 : Int) = (30595622487 : Int) * 549755813888 * (1130107250263 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082F00LogDown - (1 : Rat)) / (q11EdgeS000G018082F00LogDown + (1 : Rat))) = N3.frac (30595622487) (1130107250263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082F00LogDown = ((q11EdgeS000G018082F00LogDown - (1 : Rat)) / (q11EdgeS000G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082F00LogDown = N3.frac (30595622487) (1130107250263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt23 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30595622487 : Int) * 1130107250263 = (30595622487 : Int) * 1130107250263 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082F00LogDown = q11EdgeS000G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082F00LogH0 : Rat := ((1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588 : Rat) / 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865)
def q11EdgeS000G018082F00LogH1 : Rat := ((1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001 : Rat) / 3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755)
def q11EdgeS000G018082F00LogH2 : Rat := ((160485623399275578165310611163862182585327616330006998879721191113068283488 : Rat) / 802007992905578851230065796799071470994660187566013633090968179688314716465)
def q11EdgeS000G018082F00LogH3 : Rat := ((17952254223797992726753783208945324527118095006231 : Rat) / 125594138089625471340971622352533454082192145993197)
def q11EdgeS000G018082F00LogH4 : Rat := ((14056991197105291229847380 : Rat) / 126437097312602892443347731)
def q11EdgeS000G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F00LogP1 : Rat := ((936092115367020065169 : Rat) / 1277142397096998913569169)
def q11EdgeS000G018082F00LogP2 : Rat := ((876268448452302403237677813106657006998561 : Rat) / 1631092702462668458973657433149785117950547350561)
def q11EdgeS000G018082F00LogP3 : Rat := ((820267985541092336322843216983973105823483425502857347309221809 : Rat) / 2083137643910594418779391679997588236349766720950684761275242025164453809)
def q11EdgeS000G018082F00LogP4 : Rat := ((767846393753005354028077688804587689054250833374292893024629062396077090133856070721 : Rat) / 2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721)
def q11EdgeS000G018082F00LogP5 : Rat := ((718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849 : Rat) / 3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849)
def q11EdgeS000G018082F00LogP6 : Rat := ((672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481 : Rat) / 4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481)
theorem q11EdgeS000G018082F00LogH6_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 6 0 = q11EdgeS000G018082F00LogH6 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082F00LogH5_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 5 1 = q11EdgeS000G018082F00LogH5 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277142397096998913569169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH6)) = q11EdgeS000G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 5 0 q11EdgeS000G018082F00LogH6 q11EdgeS000G018082F00LogH5 q11EdgeS000G018082F00LogH6_exact hBridge32
theorem q11EdgeS000G018082F00LogH4_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 4 2 = q11EdgeS000G018082F00LogH4 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH4 = N3.frac (14056991197105291229847380) (126437097312602892443347731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14048566368066988049260859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (1 : Int) * (14048566368066988049260859 : Int) = (936092115367020065169 : Int) * 1277142397096998913569169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH5) = N3.frac (936092115367020065169) (14048566368066988049260859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14048566368066988049260859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126437097312602892443347731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14048566368066988049260859 + (936092115367020065169 : Int) * 9) * (126437097312602892443347731 : Int) = (14056991197105291229847380 : Int) * 9 * 14048566368066988049260859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH5)) = N3.frac (14056991197105291229847380) (126437097312602892443347731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126437097312602892443347731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126437097312602892443347731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14056991197105291229847380 : Int) * 126437097312602892443347731 = (14056991197105291229847380 : Int) * 126437097312602892443347731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH5)) = q11EdgeS000G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 4 1 q11EdgeS000G018082F00LogH5 q11EdgeS000G018082F00LogH4 q11EdgeS000G018082F00LogH5_exact hBridge32
theorem q11EdgeS000G018082F00LogH3_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 3 3 = q11EdgeS000G018082F00LogH3 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH3 = N3.frac (17952254223797992726753783208945324527118095006231) (125594138089625471340971622352533454082192145993197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH4 = N3.frac (14056991197105291229847380) (126437097312602892443347731) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126437097312602892443347731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17942019727089353048710231764647636297456020856171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (14056991197105291229847380 : Int) * (17942019727089353048710231764647636297456020856171 : Int) = (1462070958377096863364492042526889951724878580 : Int) * 1277142397096998913569169 * 126437097312602892443347731 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH4) = N3.frac (1462070958377096863364492042526889951724878580) (17942019727089353048710231764647636297456020856171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17942019727089353048710231764647636297456020856171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125594138089625471340971622352533454082192145993197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17942019727089353048710231764647636297456020856171 + (1462070958377096863364492042526889951724878580 : Int) * 7) * (125594138089625471340971622352533454082192145993197 : Int) = (17952254223797992726753783208945324527118095006231 : Int) * 7 * 17942019727089353048710231764647636297456020856171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH4)) = N3.frac (17952254223797992726753783208945324527118095006231) (125594138089625471340971622352533454082192145993197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125594138089625471340971622352533454082192145993197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125594138089625471340971622352533454082192145993197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17952254223797992726753783208945324527118095006231 : Int) * 125594138089625471340971622352533454082192145993197 = (17952254223797992726753783208945324527118095006231 : Int) * 125594138089625471340971622352533454082192145993197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH4)) = q11EdgeS000G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 3 2 q11EdgeS000G018082F00LogH4 q11EdgeS000G018082F00LogH3 q11EdgeS000G018082F00LogH4_exact hBridge32
theorem q11EdgeS000G018082F00LogH2_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 2 4 = q11EdgeS000G018082F00LogH2 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH2 = N3.frac (160485623399275578165310611163862182585327616330006998879721191113068283488) (802007992905578851230065796799071470994660187566013633090968179688314716465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH3 = N3.frac (17952254223797992726753783208945324527118095006231) (125594138089625471340971622352533454082192145993197) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125594138089625471340971622352533454082192145993197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160401598581115770246013159359814294198932037513202726618193635937662943293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (17952254223797992726753783208945324527118095006231 : Int) * (160401598581115770246013159359814294198932037513202726618193635937662943293 : Int) = (16804963631961583859490360809577677279115763360854452305511035081068039 : Int) * 1277142397096998913569169 * 125594138089625471340971622352533454082192145993197 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH3) = N3.frac (16804963631961583859490360809577677279115763360854452305511035081068039) (160401598581115770246013159359814294198932037513202726618193635937662943293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160401598581115770246013159359814294198932037513202726618193635937662943293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (802007992905578851230065796799071470994660187566013633090968179688314716465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160401598581115770246013159359814294198932037513202726618193635937662943293 + (16804963631961583859490360809577677279115763360854452305511035081068039 : Int) * 5) * (802007992905578851230065796799071470994660187566013633090968179688314716465 : Int) = (160485623399275578165310611163862182585327616330006998879721191113068283488 : Int) * 5 * 160401598581115770246013159359814294198932037513202726618193635937662943293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH3)) = N3.frac (160485623399275578165310611163862182585327616330006998879721191113068283488) (802007992905578851230065796799071470994660187566013633090968179688314716465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (802007992905578851230065796799071470994660187566013633090968179688314716465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802007992905578851230065796799071470994660187566013633090968179688314716465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160485623399275578165310611163862182585327616330006998879721191113068283488 : Int) * 802007992905578851230065796799071470994660187566013633090968179688314716465 = (160485623399275578165310611163862182585327616330006998879721191113068283488 : Int) * 802007992905578851230065796799071470994660187566013633090968179688314716465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH3)) = q11EdgeS000G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 2 3 q11EdgeS000G018082F00LogH3 q11EdgeS000G018082F00LogH2 q11EdgeS000G018082F00LogH3_exact hBridge32
theorem q11EdgeS000G018082F00LogH1_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 1 5 = q11EdgeS000G018082F00LogH1 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH1 = N3.frac (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001) (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH2 = N3.frac (160485623399275578165310611163862182585327616330006998879721191113068283488) (802007992905578851230065796799071470994660187566013633090968179688314716465) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (802007992905578851230065796799071470994660187566013633090968179688314716465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (160485623399275578165310611163862182585327616330006998879721191113068283488 : Int) * (1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585 : Int) = (150229326693822809391303143641944816029303413528466308194775437738412675184570122173312726629472 : Int) * 1277142397096998913569169 * 802007992905578851230065796799071470994660187566013633090968179688314716465 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH2) = N3.frac (150229326693822809391303143641944816029303413528466308194775437738412675184570122173312726629472) (1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585 + (150229326693822809391303143641944816029303413528466308194775437738412675184570122173312726629472 : Int) * 3) * (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 : Int) = (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001 : Int) * 3 * 1024278410550383872718103577710861570224190417742652024173316802507626126956593940769026601400667585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH2)) = N3.frac (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001) (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001 : Int) * 3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 = (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001 : Int) * 3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH2)) = q11EdgeS000G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 1 4 q11EdgeS000G018082F00LogH2 q11EdgeS000G018082F00LogH1 q11EdgeS000G018082F00LogH2_exact hBridge32
theorem q11EdgeS000G018082F00LogH0_exact : hsum (q11EdgeS000G018082F00LogY ^ 2) 0 6 = q11EdgeS000G018082F00LogH0 := by
  have hBridge1 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt2 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge6 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge8 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F00LogH0 = N3.frac (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588) (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F00LogH1 = N3.frac (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001) (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755) := rfl
  have hInt19 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (936092115367020065169 : Int) * (1024729098530465341146277487141787404672278327983237423097901128820841364982147651135546539580556001 : Int) * (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) = (319746943173840944550345809651614552337523424905485123652992758367926715864189797964971552452747482553773405470758009723 : Int) * 1277142397096998913569169 * 3072835231651151618154310733132584710672571253227956072519950407522878380869781822307079804202002755 := rfl
  have hBridge23 : ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH1) = N3.frac (319746943173840944550345809651614552337523424905485123652992758367926715864189797964971552452747482553773405470758009723) (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 + (319746943173840944550345809651614552337523424905485123652992758367926715864189797964971552452747482553773405470758009723 : Int) * 1) * (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) = (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588 : Int) * 1 * 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH1)) = N3.frac (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588) (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588 : Int) * 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 = (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588 : Int) * 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F00LogY ^ 2) * q11EdgeS000G018082F00LogH1)) = q11EdgeS000G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 0 5 q11EdgeS000G018082F00LogH1 q11EdgeS000G018082F00LogH0 q11EdgeS000G018082F00LogH1_exact hBridge32
theorem q11EdgeS000G018082F00LogP0_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F00LogP0 := by
  have hBridge1 : q11EdgeS000G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082F00LogP1_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F00LogP1 := by
  have hBridge1 : q11EdgeS000G018082F00LogP1 = N3.frac (936092115367020065169) (1277142397096998913569169) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (936092115367020065169 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP0 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (936092115367020065169 : Int) * 1277142397096998913569169 = (936092115367020065169 : Int) * 1277142397096998913569169 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP0 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 0 q11EdgeS000G018082F00LogP0 q11EdgeS000G018082F00LogP1 q11EdgeS000G018082F00LogP0_exact hBridge19
theorem q11EdgeS000G018082F00LogP2_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F00LogP2 := by
  have hBridge1 : q11EdgeS000G018082F00LogP2 = N3.frac (876268448452302403237677813106657006998561) (1631092702462668458973657433149785117950547350561) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP1 = N3.frac (936092115367020065169) (1277142397096998913569169) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631092702462668458973657433149785117950547350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (936092115367020065169 : Int) * (936092115367020065169 : Int) * (1631092702462668458973657433149785117950547350561 : Int) = (876268448452302403237677813106657006998561 : Int) * 1277142397096998913569169 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP1 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (876268448452302403237677813106657006998561) (1631092702462668458973657433149785117950547350561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631092702462668458973657433149785117950547350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631092702462668458973657433149785117950547350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (876268448452302403237677813106657006998561 : Int) * 1631092702462668458973657433149785117950547350561 = (876268448452302403237677813106657006998561 : Int) * 1631092702462668458973657433149785117950547350561 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP1 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 1 q11EdgeS000G018082F00LogP1 q11EdgeS000G018082F00LogP2 q11EdgeS000G018082F00LogP1_exact hBridge19
theorem q11EdgeS000G018082F00LogP3_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F00LogP3 := by
  have hBridge1 : q11EdgeS000G018082F00LogP3 = N3.frac (820267985541092336322843216983973105823483425502857347309221809) (2083137643910594418779391679997588236349766720950684761275242025164453809) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP2 = N3.frac (876268448452302403237677813106657006998561) (1631092702462668458973657433149785117950547350561) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (1631092702462668458973657433149785117950547350561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2083137643910594418779391679997588236349766720950684761275242025164453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876268448452302403237677813106657006998561 : Int) * (936092115367020065169 : Int) * (2083137643910594418779391679997588236349766720950684761275242025164453809 : Int) = (820267985541092336322843216983973105823483425502857347309221809 : Int) * 1631092702462668458973657433149785117950547350561 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP2 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (820267985541092336322843216983973105823483425502857347309221809) (2083137643910594418779391679997588236349766720950684761275242025164453809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2083137643910594418779391679997588236349766720950684761275242025164453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2083137643910594418779391679997588236349766720950684761275242025164453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (820267985541092336322843216983973105823483425502857347309221809 : Int) * 2083137643910594418779391679997588236349766720950684761275242025164453809 = (820267985541092336322843216983973105823483425502857347309221809 : Int) * 2083137643910594418779391679997588236349766720950684761275242025164453809 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP2 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 2 q11EdgeS000G018082F00LogP2 q11EdgeS000G018082F00LogP3 q11EdgeS000G018082F00LogP2_exact hBridge19
theorem q11EdgeS000G018082F00LogP4_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F00LogP4 := by
  have hBridge1 : q11EdgeS000G018082F00LogP4 = N3.frac (767846393753005354028077688804587689054250833374292893024629062396077090133856070721) (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP3 = N3.frac (820267985541092336322843216983973105823483425502857347309221809) (2083137643910594418779391679997588236349766720950684761275242025164453809) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (2083137643910594418779391679997588236349766720950684761275242025164453809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (820267985541092336322843216983973105823483425502857347309221809 : Int) * (936092115367020065169 : Int) * (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 : Int) = (767846393753005354028077688804587689054250833374292893024629062396077090133856070721 : Int) * 2083137643910594418779391679997588236349766720950684761275242025164453809 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP3 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (767846393753005354028077688804587689054250833374292893024629062396077090133856070721) (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767846393753005354028077688804587689054250833374292893024629062396077090133856070721 : Int) * 2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 = (767846393753005354028077688804587689054250833374292893024629062396077090133856070721 : Int) * 2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP3 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 3 q11EdgeS000G018082F00LogP3 q11EdgeS000G018082F00LogP4 q11EdgeS000G018082F00LogP3_exact hBridge19
theorem q11EdgeS000G018082F00LogP5_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F00LogP5 := by
  have hBridge1 : q11EdgeS000G018082F00LogP5 = N3.frac (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849) (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP4 = N3.frac (767846393753005354028077688804587689054250833374292893024629062396077090133856070721) (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767846393753005354028077688804587689054250833374292893024629062396077090133856070721 : Int) * (936092115367020065169 : Int) * (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 : Int) = (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849 : Int) * 2660463404026971097969100201846393688894001085045849413437186500019808121965179066932536627014721 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP4 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849) (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849 : Int) * 3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 = (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849 : Int) * 3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP4 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 4 q11EdgeS000G018082F00LogP4 q11EdgeS000G018082F00LogP5 q11EdgeS000G018082F00LogP4_exact hBridge19
theorem q11EdgeS000G018082F00LogP6_exact : (q11EdgeS000G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F00LogP6 := by
  have hBridge1 : q11EdgeS000G018082F00LogP6 = N3.frac (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481) (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481) := rfl
  have hBridge2 : q11EdgeS000G018082F00LogP5 = N3.frac (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849) (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849) := rfl
  have hBridge3 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hInt4 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge8 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge10 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge9.trans hBridge8
  have hInt11 : (3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (718774955005188602933476672622389301550610687696720669702399303876003675009106543257686206924287692816849 : Int) * (936092115367020065169 : Int) * (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 : Int) = (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481 : Int) * 3397790609207847380491127778111333401666912398253545301762590027410894041443503013405411227429485033726276311459614736849 * 1277142397096998913569169 := rfl
  have hBridge15 : (q11EdgeS000G018082F00LogP5 * (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481) (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481 : Int) * 4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 = (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481 : Int) * 4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 := rfl
  have hBridge19 : (q11EdgeS000G018082F00LogP5 * (q11EdgeS000G018082F00LogY ^ 2)) = q11EdgeS000G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00LogY ^ 2) 5 q11EdgeS000G018082F00LogP5 q11EdgeS000G018082F00LogP6 q11EdgeS000G018082F00LogP5_exact hBridge19
def q11EdgeS000G018082F00LogPositive : QI := ⟨((1172959654111 : Rat) / 549755813888), ((36654989191 : Rat) / 17179869184)⟩
theorem q11EdgeS000G018082F00LogPositive_exact : logPos q11EdgeS000G018082F00LogArgument q11EdgeS000G018082F00LogK = q11EdgeS000G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082F00LogArgument q11EdgeS000G018082F00LogK q11EdgeS000G018082F00LogDown q11EdgeS000G018082F00LogUp q11EdgeS000G018082F00LogY q11EdgeS000G018082F00LogH0 q11EdgeS000G018082F00LogP6 q11EdgeS000G018082F00LogPositive
    q11EdgeS000G018082F00LogDown_exact q11EdgeS000G018082F00LogUp_exact q11EdgeS000G018082F00LogY_exact q11EdgeS000G018082F00LogH0_exact q11EdgeS000G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00LogDown = N3.frac (580351436375) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082F00LogUp = N3.frac (1160702872751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F00LogY = N3.frac (30595622487) (1130107250263) := rfl
  have hBridge7 : q11EdgeS000G018082F00LogH0 = N3.frac (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588) (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865) := rfl
  have hBridge8 : q11EdgeS000G018082F00LogP6 = N3.frac (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481) (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580351436375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580351436374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130107250263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130107250262 rfl
  have hInt15 : (0 : Int) * 1130107250263 ≤ (30595622487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30595622487 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30595622487 : Int) * (1308469131488195082433634540382514974194098796752520426302250153311562132671612849959048294112804485467170153317422431696588 : Int) * (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) = (40033427582905581239149327628867184726067193848621056528899951049358427903465275498765215016476710630193815843093767400094349373974356 : Int) * 1130107250263 * 1308149384545021241489084194572863359641761273327614941178597160553194205955748660161083322560351737984616379911951673686865 := rfl
  have hBridge21 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0) = N3.frac (40033427582905581239149327628867184726067193848621056528899951049358427903465275498765215016476710630193815843093767400094349373974356) (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40033427582905581239149327628867184726067193848621056528899951049358427903465275498765215016476710630193815843093767400094349373974356 : Int) * (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) = (80066855165811162478298655257734369452134387697242113057799902098716855806930550997530430032953421260387631686187534800188698747948712 : Int) * 1 * 1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) = N3.frac (80066855165811162478298655257734369452134387697242113057799902098716855806930550997530430032953421260387631686187534800188698747948712) (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4904057969617783765670716647670740506714113002930859504492151100004748594230210778791900654649131974881215496595821627946478459389385383041636096182069280503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30595622487 : Int) * (672839568103641666121742746560035670599494537771221257616133711641579894231278291435552251620984420462898976112179573161232481 : Int) * (4904057969617783765670716647670740506714113002930859504492151100004748594230210778791900654649131974881215496595821627946478459389385383041636096182069280503 : Int) = (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 1130107250263 * 4339462443477382472359296038000150559798703535176683872031334408004645262584581308306937921656911148464402705627880642626039121843291505294608481 := rfl
  have hBridge31 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) = N3.frac (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247) (4904057969617783765670716647670740506714113002930859504492151100004748594230210778791900654649131974881215496595821627946478459389385383041636096182069280503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130107250263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30595622487 : Int) * (30595622487 : Int) * (1277142397096998913569169 : Int) = (936092115367020065169 : Int) * 1130107250263 * 1130107250263 := rfl
  have hBridge36 : (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) = N3.frac (936092115367020065169) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082F00LogY ^ 2) = (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogY) := pow_two q11EdgeS000G018082F00LogY
  have hBridge38 : (q11EdgeS000G018082F00LogY ^ 2) = N3.frac (936092115367020065169) (1277142397096998913569169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277142397096998913569169 - (936092115367020065169 : Int) * 1) * (1277142397096998913569169 : Int) = (1276206304981631893504000 : Int) * 1 * 1277142397096998913569169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2)) = N3.frac (1276206304981631893504000) (1277142397096998913569169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4904057969617783765670716647670740506714113002930859504492151100004748594230210778791900654649131974881215496595821627946478459389385383041636096182069280503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277142397096998913569169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4900463499643960365193547171024510729741235650111891298495711540667491011979663599406123667058841260294482227925276665732789229690205305654588387411099648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276206304981631893504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 1277142397096998913569169 * (4900463499643960365193547171024510729741235650111891298495711540667491011979663599406123667058841260294482227925276665732789229690205305654588387411099648000 : Int) = (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 4904057969617783765670716647670740506714113002930859504492151100004748594230210778791900654649131974881215496595821627946478459389385383041636096182069280503 * (1276206304981631893504000 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))) = N3.frac (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247) (4900463499643960365193547171024510729741235650111891298495711540667491011979663599406123667058841260294482227925276665732789229690205305654588387411099648000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4900463499643960365193547171024510729741235650111891298495711540667491011979663599406123667058841260294482227925276665732789229690205305654588387411099648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * (2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 : Int) = (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 1 * 4900463499643960365193547171024510729741235650111891298495711540667491011979663599406123667058841260294482227925276665732789229690205305654588387411099648000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2)))) = N3.frac (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247) (2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G018082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G018082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G018082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160702872751 : Int) * 549755813888 - (580351436375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160702872750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580351436375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160702872750 : Int) = (1 : Int) * 1099511627776 * (580351436375 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) / q11EdgeS000G018082F00LogDown) = N3.frac (1) (1160702872750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((80066855165811162478298655257734369452134387697242113057799902098716855806930550997530430032953421260387631686187534800188698747948712 : Int) * 2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 - (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495) * (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) = (10218182538265934945584756436890339020327555144942194785879503386360997004772412430429747832978273966438737514547393844479528799612493054047189924375279865781 : Int) * 1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 * 2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) = N3.frac (10218182538265934945584756436890339020327555144942194785879503386360997004772412430429747832978273966438737514547393844479528799612493054047189924375279865781) (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10218182538265934945584756436890339020327555144942194785879503386360997004772412430429747832978273966438737514547393844479528799612493054047189924375279865781 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) * (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Int) = (1535575624321418286090568183180472249936966863896617450746716061144529857536446205358405914513092512327444314237463089313783151313414785880785242296104856478325525084081517 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogK : Rat) * L2.lo)) = N3.frac (1535575624321418286090568183180472249936966863896617450746716061144529857536446205358405914513092512327444314237463089313783151313414785880785242296104856478325525084081517) (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((80066855165811162478298655257734369452134387697242113057799902098716855806930550997530430032953421260387631686187534800188698747948712 : Int) * 2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 + (20585945420015146906584538456281369258916019850666847970972600601899895496149579672200521980958473135791334862747077183193866172318400247 : Int) * 1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495) * (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) = (10218182538265934948754992031572671643941574067209525651752570443363691592302192923122331739385309235957617899614998707391394368475542940259045314912313503819 : Int) * 1478349103901409744546155430658832679163174881342552485119418925500549836034074816192188328301906975479887866497205056000003656450895495 * 2450231749821980182596773585512255364870617825055945649247855770333745505989831799703061833529420630147241113962638332866394614845102652827294193705549824000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) = N3.frac (10218182538265934948754992031572671643941574067209525651752570443363691592302192923122331739385309235957617899614998707391394368475542940259045314912313503819) (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160702872750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10218182538265934948754992031572671643941574067209525651752570443363691592302192923122331739385309235957617899614998707391394368475542940259045314912313503819 : Int) * 1160702872750 + (1 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) * (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) = (10218182538428481151720175029617380813534213608727398208882680996880528224354629965702415289520673335048295702472480750075623739123245065835672913784345030731 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 * 1160702872750 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) / q11EdgeS000G018082F00LogDown)) = N3.frac (10218182538428481151720175029617380813534213608727398208882680996880528224354629965702415289520673335048295702472480750075623739123245065835672913784345030731) (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10218182538428481151720175029617380813534213608727398208882680996880528224354629965702415289520673335048295702472480750075623739123245065835672913784345030731 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000) * (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Int) = (1535575624322038350660809814218893572627497691083348920520154668658367498926516060927176371469673820747018920070403698563508903712234218965962168510087567803982816339063443 : Int) * 188667844736292474059951566084443663095037572529307814992084894315698403961217048577135761181765388521337565775123151630712385343072904267701652915327336448000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) / q11EdgeS000G018082F00LogDown)) + ((q11EdgeS000G018082F00LogK : Rat) * L2.hi)) = N3.frac (1535575624322038350660809814218893572627497691083348920520154668658367498926516060927176371469673820747018920070403698563508903712234218965962168510087567803982816339063443) (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345919308222 : Int) * 719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 ≤ (1535575624321418286090568183180472249936966863896617450746716061144529857536446205358405914513092512327444314237463089313783151313414785880785242296104856478325525084081517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240511699923570878569939096361822788055670860762651611198605325759052680532282257591082233203139880927613847754077407391216211521820902279879209901532948008388022545416192 rfl
  have hInt114 : (1535575624321418286090568183180472249936966863896617450746716061144529857536446205358405914513092512327444314237463089313783151313414785880785242296104856478325525084081517 : Int) * 1099511627776 < ((2345919308222 : Int)+1) * 719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479199011503326071426824385100440941402327691671536525825644301604909126570749086163250351871343565274998326375878462782094584617220633165149678477859051991611977454583807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogK : Rat) * L2.lo))) = N3.frac (2345919308222) 1099511627776 := root129_rdn_cert (2345919308222 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345919308224 : Int)-1) * 719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 < (1535575624322038350660809814218893572627497691083348920520154668658367498926516060927176371469673820747018920070403698563508903712234218965962168510087567803982816339063443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202569193449275561269009323672072760188545347926888750516765227771349132197274353066807024631025275575115270523245638830197027567171165327226143117500088896495348264992767 rfl
  have hInt118 : (1535575624322038350660809814218893572627497691083348920520154668658367498926516060927176371469673820747018920070403698563508903712234218965962168510087567803982816339063443 : Int) * 1099511627776 ≤ (2345919308224 : Int) * 719710711426896949996763481462263729457998552434188137024249627363961807103031343754332585074483446202612174129955870173310796139041535445028888379392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517141517977621388727754157790190969269453204507299386507484399592612674905756990687525560443458170627496903606710231343113768571870370117802745261891911103504651735007232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) / q11EdgeS000G018082F00LogDown)) + ((q11EdgeS000G018082F00LogK : Rat) * L2.hi))) = N3.frac (2345919308224) 1099511627776 := root129_rup_cert (2345919308224 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082F00LogPositive.lo = N3.frac (1172959654111) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G018082F00LogPositive.hi = N3.frac (36654989191) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345919308222 : Int) * 549755813888 = (1172959654111 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogK : Rat) * L2.lo))) = q11EdgeS000G018082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345919308224 : Int) * 17179869184 = (36654989191 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F00LogY * q11EdgeS000G018082F00LogP6) / ((1 : Rat) - (q11EdgeS000G018082F00LogY ^ 2))))) + ((q11EdgeS000G018082F00LogUp - q11EdgeS000G018082F00LogDown) / q11EdgeS000G018082F00LogDown)) + ((q11EdgeS000G018082F00LogK : Rat) * L2.hi))) = q11EdgeS000G018082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082F00LogValue : QI := ⟨((1172959654111 : Rat) / 549755813888), ((36654989191 : Rat) / 17179869184)⟩
theorem q11EdgeS000G018082F00LogValue_exact : logI q11EdgeS000G018082F00LogArgument = q11EdgeS000G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082F00LogArgument q11EdgeS000G018082F00LogK q11EdgeS000G018082F00LogPositive q11EdgeS000G018082F00LogValue q11EdgeS000G018082F00LogK_exact q11EdgeS000G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00LogArgument = N3.frac (540712087945749077443799914530080096041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (540712087945749077443799914530080096041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540712087945749077443799914530080096040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F00LogPositive.lo = N3.frac (1172959654111) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G018082F00LogPositive.hi = N3.frac (36654989191) (17179869184) := rfl
  have hBridge11 : q11EdgeS000G018082F00LogValue.lo = N3.frac (1172959654111) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G018082F00LogValue.hi = N3.frac (36654989191) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172959654111 : Int) * 549755813888 = (1172959654111 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G018082F00LogPositive.lo = q11EdgeS000G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36654989191 : Int) * 17179869184 = (36654989191 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS000G018082F00LogPositive.hi = q11EdgeS000G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082F00AtanMagnitude : Rat := ((23251763496750564429 : Rat) / 259965838000000000)
def q11EdgeS000G018082F00AtanReduced : Rat := ((259965838000000000 : Rat) / 23251763496750564429)
def q11EdgeS000G018082F00AtanRatio : Rat := ((259965838000000000 : Rat) / 23251763496750564429)
def q11EdgeS000G018082F00AtanDown : Rat := ((3073266483 : Rat) / 274877906944)
def q11EdgeS000G018082F00AtanUp : Rat := ((12293065933 : Rat) / 1099511627776)
def q11EdgeS000G018082F00AtanIndex : Nat := 0
theorem q11EdgeS000G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082F00AtanArgument = q11EdgeS000G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082F00AtanArgument = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (23251763496750564429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23251763496750564429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082F00AtanMagnitude = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23251763496750564429 : Int) * 259965838000000000 = (23251763496750564429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082F00AtanArgument = q11EdgeS000G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082F00AtanMagnitude = q11EdgeS000G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G018082F00AtanMagnitude = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (23251763496750564429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22991797658750564428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (23251763496750564429 : Int) = (259965838000000000 : Int) * 1 * (23251763496750564429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082F00AtanMagnitude) = N3.frac (259965838000000000) (23251763496750564429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082F00AtanReduced = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hInt14 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 23251763496750564429 = (259965838000000000 : Int) * 23251763496750564429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082F00AtanMagnitude) = q11EdgeS000G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082F00AtanIndex_exact : atIdx q11EdgeS000G018082F00AtanReduced = q11EdgeS000G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G018082F00AtanReduced = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23251763496750564429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23251763496750564428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 23251763496750564429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21172036792750564428 rfl
  have hBridge13 : q11EdgeS000G018082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082F00AtanIndex]
theorem q11EdgeS000G018082F00AtanRatio_exact : (q11EdgeS000G018082F00AtanReduced - (q11EdgeS000G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082F00AtanReduced * ((q11EdgeS000G018082F00AtanIndex : Rat) / 4)) = q11EdgeS000G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G018082F00AtanReduced = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 23251763496750564429) * (23251763496750564429 : Int) = (259965838000000000 : Int) * 23251763496750564429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082F00AtanReduced - ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (23251763496750564429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23251763496750564429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082F00AtanReduced * ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082F00AtanReduced * ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (23251763496750564429 : Int) = (259965838000000000 : Int) * 23251763496750564429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F00AtanReduced - ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F00AtanReduced * ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (23251763496750564429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082F00AtanRatio = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hInt35 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23251763496750564429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 23251763496750564429 = (259965838000000000 : Int) * 23251763496750564429 := rfl
  have hBridge38 : ((q11EdgeS000G018082F00AtanReduced - ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F00AtanReduced * ((q11EdgeS000G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082F00AtanDown_exact : rdn q11EdgeS000G018082F00AtanRatio = q11EdgeS000G018082F00AtanDown := by
  have hBridge1 : q11EdgeS000G018082F00AtanRatio = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hInt2 : 0 < (23251763496750564429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12293065932 : Int) * 23251763496750564429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4706360004089067172 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((12293065932 : Int)+1) * 23251763496750564429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18545403492661497256 rfl
  have hBridge5 : (rdn q11EdgeS000G018082F00AtanRatio) = N3.frac (12293065932) 1099511627776 := root129_rdn_cert (12293065932 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12293065932 : Int) * 274877906944 = (3073266483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082F00AtanRatio) = q11EdgeS000G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082F00AtanUp_exact : rup q11EdgeS000G018082F00AtanRatio = q11EdgeS000G018082F00AtanUp := by
  have hBridge1 : q11EdgeS000G018082F00AtanRatio = N3.frac (259965838000000000) (23251763496750564429) := rfl
  have hInt2 : 0 < (23251763496750564429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12293065933 : Int)-1) * 23251763496750564429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706360004089067171 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (12293065933 : Int) * 23251763496750564429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18545403492661497257 rfl
  have hBridge5 : (rup q11EdgeS000G018082F00AtanRatio) = N3.frac (12293065933) 1099511627776 := root129_rup_cert (12293065933 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F00AtanUp = N3.frac (12293065933) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12293065933 : Int) * 1099511627776 = (12293065933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082F00AtanRatio) = q11EdgeS000G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082F00AtanH0 : Rat := ((135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G018082F00AtanH1 : Rat := ((1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G018082F00AtanH2 : Rat := ((4744526987808036989450138215012539355255602477572527208814583354677731 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G018082F00AtanH3 : Rat := ((62792793503842258464605428914215502412594214391 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G018082F00AtanH4 : Rat := ((831051496283177776906895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F00AtanP1 : Rat := ((9444966875531189289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G018082F00AtanP2 : Rat := ((89207399279881396103201765810748325521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G018082F00AtanP3 : Rat := ((842560931250764655120514070324412570112118028466440544569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G018082F00AtanP4 : Rat := ((7957960086280183828044326085045293306872690527416356618436336465105379921441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G018082F00AtanP5 : Rat := ((75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G018082F00AtanP6 : Rat := ((709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G018082F00AtanH6_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 6 0 = q11EdgeS000G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082F00AtanH5_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 5 1 = q11EdgeS000G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9444966875531189289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH6)) = q11EdgeS000G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 5 0 q11EdgeS000G018082F00AtanH6 q11EdgeS000G018082F00AtanH5 q11EdgeS000G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_617d8730757be818 : q11EdgeS000G018082F00AtanH4 = N3.frac (831051496283177776906895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanH4_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 4 2 = q11EdgeS000G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH4 = N3.frac (831051496283177776906895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_617d8730757be818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9444966875531189289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-9444966875531189289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH5) = N3.frac (-9444966875531189289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-9444966875531189289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831051496283177776906895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH5)) = N3.frac (831051496283177776906895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831051496283177776906895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831051496283177776906895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH5)) = q11EdgeS000G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 4 1 q11EdgeS000G018082F00AtanH5 q11EdgeS000G018082F00AtanH4 q11EdgeS000G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_918929622906ee46 : q11EdgeS000G018082F00AtanH3 = N3.frac (62792793503842258464605428914215502412594214391) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanH3_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 3 3 = q11EdgeS000G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH3 = N3.frac (62792793503842258464605428914215502412594214391) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_918929622906ee46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH4 = N3.frac (831051496283177776906895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_617d8730757be818
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9444966875531189289 : Int) * (831051496283177776906895 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-872139317139471708450534508897655463805295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH4) = N3.frac (-872139317139471708450534508897655463805295) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-872139317139471708450534508897655463805295 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62792793503842258464605428914215502412594214391 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH4)) = N3.frac (62792793503842258464605428914215502412594214391) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62792793503842258464605428914215502412594214391 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62792793503842258464605428914215502412594214391 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH4)) = q11EdgeS000G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 3 2 q11EdgeS000G018082F00AtanH4 q11EdgeS000G018082F00AtanH3 q11EdgeS000G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e352f38202fb68b : q11EdgeS000G018082F00AtanH2 = N3.frac (4744526987808036989450138215012539355255602477572527208814583354677731) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanH2_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 2 4 = q11EdgeS000G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH2 = N3.frac (4744526987808036989450138215012539355255602477572527208814583354677731) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e352f38202fb68b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH3 = N3.frac (62792793503842258464605428914215502412594214391) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_918929622906ee46
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9444966875531189289 : Int) * (62792793503842258464605428914215502412594214391 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-84725122095122882251288060583128660906988158922709571930409836857 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH3) = N3.frac (-84725122095122882251288060583128660906988158922709571930409836857) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-84725122095122882251288060583128660906988158922709571930409836857 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744526987808036989450138215012539355255602477572527208814583354677731 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH3)) = N3.frac (4744526987808036989450138215012539355255602477572527208814583354677731) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744526987808036989450138215012539355255602477572527208814583354677731 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744526987808036989450138215012539355255602477572527208814583354677731 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH3)) = q11EdgeS000G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 2 3 q11EdgeS000G018082F00AtanH3 q11EdgeS000G018082F00AtanH2 q11EdgeS000G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2b71bced5a9c555 : q11EdgeS000G018082F00AtanH1 = N3.frac (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanH1_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 1 5 = q11EdgeS000G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH1 = N3.frac (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2b71bced5a9c555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH2 = N3.frac (4744526987808036989450138215012539355255602477572527208814583354677731) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2e352f38202fb68b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9444966875531189289 : Int) * (4744526987808036989450138215012539355255602477572527208814583354677731 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-44811900239910680141426342741876781339407262465043191790618336975840918660163123754023259 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH2) = N3.frac (-44811900239910680141426342741876781339407262465043191790618336975840918660163123754023259) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-44811900239910680141426342741876781339407262465043191790618336975840918660163123754023259 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH2)) = N3.frac (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH2)) = q11EdgeS000G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 1 4 q11EdgeS000G018082F00AtanH2 q11EdgeS000G018082F00AtanH1 q11EdgeS000G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a38b64146c430b07 : q11EdgeS000G018082F00AtanH0 = N3.frac (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanH0_exact : hsum (-q11EdgeS000G018082F00AtanDown ^ 2) 0 6 = q11EdgeS000G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge8 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (-9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F00AtanH0 = N3.frac (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a38b64146c430b07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F00AtanH1 = N3.frac (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e2b71bced5a9c555
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9444966875531189289 : Int) * (1792457223473628023875807926772027151381273964638628770984431740420928021035755812070127621103 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-5643233033838341066559528520825762519439780086314228124186841095922809280568414050601746910577178224105987988589 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH1) = N3.frac (-5643233033838341066559528520825762519439780086314228124186841095922809280568414050601746910577178224105987988589) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-5643233033838341066559528520825762519439780086314228124186841095922809280568414050601746910577178224105987988589 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH1)) = N3.frac (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F00AtanDown ^ 2)) * q11EdgeS000G018082F00AtanH1)) = q11EdgeS000G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F00AtanDown ^ 2) 0 5 q11EdgeS000G018082F00AtanH1 q11EdgeS000G018082F00AtanH0 q11EdgeS000G018082F00AtanH1_exact hBridge33
theorem q11EdgeS000G018082F00AtanP0_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4839cee78cdba8d : q11EdgeS000G018082F00AtanP1 = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP1_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP1 = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b4839cee78cdba8d
  have hBridge2 : q11EdgeS000G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP0 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9444966875531189289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (9444966875531189289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP0 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 0 q11EdgeS000G018082F00AtanP0 q11EdgeS000G018082F00AtanP1 q11EdgeS000G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ebda58e2293562b0 : q11EdgeS000G018082F00AtanP2 = N3.frac (89207399279881396103201765810748325521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP2_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP2 = N3.frac (89207399279881396103201765810748325521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebda58e2293562b0
  have hBridge2 : q11EdgeS000G018082F00AtanP1 = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b4839cee78cdba8d
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9444966875531189289 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (89207399279881396103201765810748325521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP1 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (89207399279881396103201765810748325521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89207399279881396103201765810748325521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (89207399279881396103201765810748325521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP1 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 1 q11EdgeS000G018082F00AtanP1 q11EdgeS000G018082F00AtanP2 q11EdgeS000G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b84992552d98451c : q11EdgeS000G018082F00AtanP3 = N3.frac (842560931250764655120514070324412570112118028466440544569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP3_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP3 = N3.frac (842560931250764655120514070324412570112118028466440544569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b84992552d98451c
  have hBridge2 : q11EdgeS000G018082F00AtanP2 = N3.frac (89207399279881396103201765810748325521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebda58e2293562b0
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89207399279881396103201765810748325521 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (842560931250764655120514070324412570112118028466440544569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP2 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (842560931250764655120514070324412570112118028466440544569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (842560931250764655120514070324412570112118028466440544569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (842560931250764655120514070324412570112118028466440544569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP2 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 2 q11EdgeS000G018082F00AtanP2 q11EdgeS000G018082F00AtanP3 q11EdgeS000G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1045928b0d379217 : q11EdgeS000G018082F00AtanP4 = N3.frac (7957960086280183828044326085045293306872690527416356618436336465105379921441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP4_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP4 = N3.frac (7957960086280183828044326085045293306872690527416356618436336465105379921441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1045928b0d379217
  have hBridge2 : q11EdgeS000G018082F00AtanP3 = N3.frac (842560931250764655120514070324412570112118028466440544569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b84992552d98451c
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (842560931250764655120514070324412570112118028466440544569 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7957960086280183828044326085045293306872690527416356618436336465105379921441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP3 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (7957960086280183828044326085045293306872690527416356618436336465105379921441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7957960086280183828044326085045293306872690527416356618436336465105379921441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7957960086280183828044326085045293306872690527416356618436336465105379921441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP3 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 3 q11EdgeS000G018082F00AtanP3 q11EdgeS000G018082F00AtanP4 q11EdgeS000G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e11b92ca29ccfebf : q11EdgeS000G018082F00AtanP5 = N3.frac (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP5_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP5 = N3.frac (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e11b92ca29ccfebf
  have hBridge2 : q11EdgeS000G018082F00AtanP4 = N3.frac (7957960086280183828044326085045293306872690527416356618436336465105379921441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1045928b0d379217
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7957960086280183828044326085045293306872690527416356618436336465105379921441 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP4 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP4 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 4 q11EdgeS000G018082F00AtanP4 q11EdgeS000G018082F00AtanP5 q11EdgeS000G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28056b9ce227dc8c : q11EdgeS000G018082F00AtanP6 = N3.frac (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanP6_exact : (q11EdgeS000G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G018082F00AtanP6 = N3.frac (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_28056b9ce227dc8c
  have hBridge2 : q11EdgeS000G018082F00AtanP5 = N3.frac (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e11b92ca29ccfebf
  have hBridge3 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3073266483 : Int) * (3073266483 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9444966875531189289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F00AtanDown ^ 2) = (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanDown) := pow_two q11EdgeS000G018082F00AtanDown
  have hBridge10 : (q11EdgeS000G018082F00AtanDown ^ 2) = N3.frac (9444966875531189289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75162669411715661384910905407359391991671134758047930889093541688392548600964447337420120645449 : Int) * (9444966875531189289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F00AtanP5 * (q11EdgeS000G018082F00AtanDown ^ 2)) = N3.frac (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F00AtanP5 * (q11EdgeS000G018082F00AtanDown ^ 2)) = q11EdgeS000G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F00AtanDown ^ 2) 5 q11EdgeS000G018082F00AtanP5 q11EdgeS000G018082F00AtanP6 q11EdgeS000G018082F00AtanP5_exact hBridge19
def q11EdgeS000G018082F00AtanSeries : QI := ⟨((408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Rat) / (715 * 2 ^ 494)), ((408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G018082F00AtanShifted : QI := ⟨((408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Rat) / (715 * 2 ^ 494)), ((408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G018082F00AtanPositive : QI := ⟨((1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G018082F00AtanValue : QI := ⟨((1714816272431 : Rat) / 1099511627776), ((1714816272433 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0398c2977750ccb1 : q11EdgeS000G018082F00AtanSeries.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_629e908538b59811 : q11EdgeS000G018082F00AtanSeries.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanSeries_exact : atser q11EdgeS000G018082F00AtanRatio = q11EdgeS000G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082F00AtanRatio q11EdgeS000G018082F00AtanDown q11EdgeS000G018082F00AtanUp q11EdgeS000G018082F00AtanH0 q11EdgeS000G018082F00AtanP6 q11EdgeS000G018082F00AtanSeries
    q11EdgeS000G018082F00AtanDown_exact q11EdgeS000G018082F00AtanUp_exact q11EdgeS000G018082F00AtanH0_exact q11EdgeS000G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00AtanDown = N3.frac (3073266483) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G018082F00AtanUp = N3.frac (12293065933) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F00AtanH0 = N3.frac (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a38b64146c430b07
  have hBridge7 : q11EdgeS000G018082F00AtanP6 = N3.frac (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_28056b9ce227dc8c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3073266483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3073266483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (3073266483 : Int) * (135438753067072183951142640815722846692442163962138658692948071735998745780241093062685938504256320337048677728691091 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (416239380300346393878657187571068804157229911920831220759613897325724569936452634968836512760530102132762964403054897431002953 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) = N3.frac (416239380300346393878657187571068804157229911920831220759613897325724569936452634968836512760530102132762964403054897431002953) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3073266483 : Int) * (709908922870155763623351416839983417753155634482951930903728467460197929796885895598859236950211561481825275395761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) = N3.frac (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat)) = N3.frac (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((416239380300346393878657187571068804157229911920831220759613897325724569936452634968836512760530102132762964403054897431002953 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) - ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat))) = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((416239380300346393878657187571068804157229911920831220759613897325724569936452634968836512760530102132762964403054897431002953 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2181739298639481869332916545504882812056560378939055204146560598778382434190756420719411305954040331661187432536036841578563 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (408852058863203797560602334260918892179615015425855229450023319854018339568590615559583384756389622218817494655439878903885918375608445741303032032869 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) + ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat))) = N3.frac (408852058863203797560602334260918892179615015425855229450023319854018339568590615559583384756389622218817494655439878903885918375608445741303032032869) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12293065933 : Int) * 274877906944 - (3073266483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G018082F00AtanUp - q11EdgeS000G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((408852058863203797560602334260918892179615015425855229450023319854018339568590615559583384756389622218817494655439878903885918375608445741303032032869 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) + ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F00AtanUp - q11EdgeS000G018082F00AtanDown)) = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082F00AtanSeries.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0398c2977750ccb1
  have hBridge52 : q11EdgeS000G018082F00AtanSeries.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_629e908538b59811
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) - ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat))) = q11EdgeS000G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanH0) + ((q11EdgeS000G018082F00AtanDown * q11EdgeS000G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F00AtanUp - q11EdgeS000G018082F00AtanDown)) = q11EdgeS000G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b82532e742863f5f : q11EdgeS000G018082F00AtanShifted.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da5156dd0879e0db : q11EdgeS000G018082F00AtanShifted.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanShifted_exact : atanS q11EdgeS000G018082F00AtanReduced = q11EdgeS000G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082F00AtanReduced q11EdgeS000G018082F00AtanRatio q11EdgeS000G018082F00AtanIndex q11EdgeS000G018082F00AtanSeries q11EdgeS000G018082F00AtanShifted
    q11EdgeS000G018082F00AtanIndex_exact q11EdgeS000G018082F00AtanRatio_exact q11EdgeS000G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00AtanSeries.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0398c2977750ccb1
  have hBridge5 : q11EdgeS000G018082F00AtanSeries.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_629e908538b59811
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082F00AtanSeries.lo) = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082F00AtanSeries.hi) = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082F00AtanShifted.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b82532e742863f5f
  have hBridge17 : q11EdgeS000G018082F00AtanShifted.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da5156dd0879e0db
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082F00AtanSeries.lo) = q11EdgeS000G018082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082F00AtanSeries.hi) = q11EdgeS000G018082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4eb451508d76e2b6 : q11EdgeS000G018082F00AtanPositive.lo = N3.frac (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_021b8b56ff1a6c7c : q11EdgeS000G018082F00AtanPositive.hi = N3.frac (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F00AtanPositive_exact : atanP q11EdgeS000G018082F00AtanMagnitude = q11EdgeS000G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082F00AtanMagnitude q11EdgeS000G018082F00AtanReduced q11EdgeS000G018082F00AtanShifted q11EdgeS000G018082F00AtanPositive
    q11EdgeS000G018082F00AtanReduced_exact q11EdgeS000G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00AtanMagnitude = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (23251763496750564429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22991797658750564428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082F00AtanShifted.lo = N3.frac (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b82532e742863f5f
  have hBridge24 : q11EdgeS000G018082F00AtanShifted.hi = N3.frac (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da5156dd0879e0db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (408852058896463937584369305572455949628570102917877858115074994292499331083096669383652473727796124699479315415500371892588658677846989111828438691429 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F00AtanShifted.hi) = N3.frac (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (408852058863203797560602094269596041836609388805035223912913993632376656272518159437917519134321861235611215520196223959449435644990866777250458390939 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F00AtanShifted.lo) = N3.frac (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082F00AtanPositive.lo = N3.frac (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eb451508d76e2b6
  have hBridge46 : q11EdgeS000G018082F00AtanPositive.hi = N3.frac (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_021b8b56ff1a6c7c
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F00AtanShifted.hi) = q11EdgeS000G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F00AtanShifted.lo) = q11EdgeS000G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082F00AtanValue_exact : atanI q11EdgeS000G018082F00AtanArgument = q11EdgeS000G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082F00AtanArgument q11EdgeS000G018082F00AtanMagnitude q11EdgeS000G018082F00AtanPositive q11EdgeS000G018082F00AtanValue
    q11EdgeS000G018082F00AtanMagnitude_exact q11EdgeS000G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00AtanArgument = N3.frac (23251763496750564429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (23251763496750564429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23251763496750564429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F00AtanPositive.lo = N3.frac (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eb451508d76e2b6
  have hBridge10 : q11EdgeS000G018082F00AtanPositive.hi = N3.frac (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_021b8b56ff1a6c7c
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1714816272431 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118665275637537245613461248248092305440414212284157320512941798490540677778085972867124423680202838470509677937420959049104430557642278079891454360815634576127819776 rfl
  have hInt13 : (1087856852266213376859774235877658839170856766683498933461724013041592846971277068319449219925670394538312051316212252230073604710557356211742453418943180514871360751 : Int) * 1099511627776 < ((1714816272431 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 578850416073692268585864382783818291000288185217547171007151084675753320114455407878506471223046148835514151985018333254097226508198698168232756839184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G018082F00AtanPositive.lo) = N3.frac (1714816272431) 1099511627776 := root129_rdn_cert (1714816272431 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1714816272433 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 118665279472175346559871001151612813718345367264854922246049298596728685687148619678665349860069034756589072797118656805240610698023717747316006965495658191867871231 rfl
  have hInt17 : (1087856852266847763689276661353557743161835555676076902165862053392522288366762407268852599907226650473562348199009902576095057307298919020277237268475456990350263057 : Int) * 1099511627776 ≤ (1714816272433 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 578850412239054167639454629880297782722357030236849569274043584569565312205392761066965545043179952549434757125320635497961046367817258500808204234504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G018082F00AtanPositive.hi) = N3.frac (1714816272433) 1099511627776 := root129_rup_cert (1714816272433 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082F00AtanValue.lo = N3.frac (1714816272431) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082F00AtanValue.hi = N3.frac (1714816272433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714816272431 : Int) * 1099511627776 = (1714816272431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082F00AtanPositive.lo) = q11EdgeS000G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714816272433 : Int) * 1099511627776 = (1714816272433 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082F00AtanPositive.hi) = q11EdgeS000G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082F00 : EV := ⟨⟨((67286131843 : Rat) / 274877906944), ((16821532961 : Rat) / 68719476736)⟩, ⟨((1172959654111 : Rat) / 1099511627776), ((36654989191 : Rat) / 34359738368)⟩, ⟨((1714816272431 : Rat) / 1099511627776), ((1714816272433 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082F00AtU_exact : edge q11EdgeS000G018082F00U q11EdgeS000G018082Y = q11EdgeS000G018082F00 := by
  refine q11Edge082_exact q11EdgeS000G018082F00U q11EdgeS000G018082Y q11EdgeS000G018082F00LogArgument q11EdgeS000G018082F00AtanArgument q11EdgeS000G018082F00LogValue q11EdgeS000G018082F00AtanValue q11EdgeS000G018082F00
    q11EdgeS000G018082F00LogArgument_exact q11EdgeS000G018082F00AtanArgument_exact q11EdgeS000G018082F00LogValue_exact q11EdgeS000G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F00U = N3.frac (23251763496750564429) (8001610911236605000) := rfl
  have hBridge5 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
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
  have hInt17 : 0 < (8001610911236605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8001610911236604999 rfl
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (23251763496750564429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23251763496750564429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082F00LogValue.lo = N3.frac (1172959654111) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G018082F00LogValue.hi = N3.frac (36654989191) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172959654111 : Int) * (1099511627776 : Int) = (1172959654111 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) = N3.frac (1172959654111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (36654989191 : Int) * (34359738368 : Int) = (36654989191 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) = N3.frac (36654989191) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082F00AtanValue.lo = N3.frac (1714816272431) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082F00AtanValue.hi = N3.frac (1714816272433) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172959654111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73448026335 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (73448026335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1759572847568792442525188096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23251763496750564429 : Int) * (73448026335 : Int) * (1759572847568792442525188096000 : Int) = (341559227528905428621461247543 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (341559227528905428621461247543) (1759572847568792442525188096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1714816272431 : Int) * (13746662871631190957228032 : Int) = (696552576997751894028125 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.lo) = N3.frac (696552576997751894028125) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1759572847568792442525188096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1759572847568792442525188096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((341559227528905428621461247543 : Int) * 13746662871631190957228032 + (696552576997751894028125 : Int) * 1759572847568792442525188096000) * (1759572847568792442525188096000 : Int) = (430717957384617671057061247543 : Int) * 1759572847568792442525188096000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.lo)) = N3.frac (430717957384617671057061247543) (1759572847568792442525188096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((36654989191 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (2295250823 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (2295250823) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274933257432623819144560640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23251763496750564429 : Int) * (2295250823 : Int) * (274933257432623819144560640000 : Int) = (53368629302118090831376775067 : Int) * 8001610911236605000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (53368629302118090831376775067) (274933257432623819144560640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1714816272433 : Int) * (13746662871631190957228032 : Int) = (696552576998564287271875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.hi) = N3.frac (696552576998564287271875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274933257432623819144560640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274933257432623819144560640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((53368629302118090831376775067 : Int) * 13746662871631190957228032 + (696552576998564287271875 : Int) * 274933257432623819144560640000) * (274933257432623819144560640000 : Int) = (67299680842089376576814275067 : Int) * 274933257432623819144560640000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.hi)) = N3.frac (67299680842089376576814275067) (274933257432623819144560640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1759572847568792442525188096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (269144527372 : Int) * 1759572847568792442525188096000 ≤ (430717957384617671057061247543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807934007156310561612646842368 rfl
  have hInt80 : (430717957384617671057061247543 : Int) * 1099511627776 < ((269144527372 : Int)+1) * 1759572847568792442525188096000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951638840412481880912541253631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.lo))) = N3.frac (269144527372) 1099511627776 := root129_rdn_cert (269144527372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274933257432623819144560640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((269144527376 : Int)-1) * 274933257432623819144560640000 < (67299680842089376576814275067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118229143019860024523061460991 rfl
  have hInt84 : (67299680842089376576814275067 : Int) * 1099511627776 ≤ (269144527376 : Int) * 274933257432623819144560640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156704114412763794621499179008 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.hi))) = N3.frac (269144527376) 1099511627776 := root129_rup_cert (269144527376 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082F00.g.lo = N3.frac (67286131843) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (269144527372 : Int) * 274877906944 = (67286131843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.lo))) = q11EdgeS000G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082F00.g.hi = N3.frac (16821532961) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (269144527376 : Int) * 68719476736 = (16821532961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F00AtanValue.hi))) = q11EdgeS000G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082F00.l.lo = N3.frac (1172959654111) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172959654111 : Int) * 1099511627776 = (1172959654111 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.lo) = q11EdgeS000G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082F00.l.hi = N3.frac (36654989191) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (36654989191 : Int) * 34359738368 = (36654989191 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F00LogValue.hi) = q11EdgeS000G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082F00.a.lo = N3.frac (1714816272431) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714816272431 : Int) * 1099511627776 = (1714816272431 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082F00AtanValue.lo = q11EdgeS000G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082F00.a.hi = N3.frac (1714816272433) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714816272433 : Int) * 1099511627776 = (1714816272433 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082F00AtanValue.hi = q11EdgeS000G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082F00_exact : edge (q11EdgeS000G018082X + frequencyEdge 0) q11EdgeS000G018082Y = q11EdgeS000G018082F00 := by
  rw [q11EdgeS000G018082F00U_exact]
  exact q11EdgeS000G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
