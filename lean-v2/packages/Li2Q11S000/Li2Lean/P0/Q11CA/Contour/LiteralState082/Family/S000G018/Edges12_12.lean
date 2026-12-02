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
def q11EdgeS000G018082F03U : Rat := ((47256596230460379429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082F03LogArgument : Rat := ((2233253469525689184721913854558646366041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082F03AtanArgument : Rat := ((47256596230460379429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082F03U_exact : q11EdgeS000G018082X + frequencyEdge 3 = q11EdgeS000G018082F03U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 2 + (7 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (47256596230460379429 : Int) * 8001610911236605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G018082X + frequencyEdge 3) = N3.frac (47256596230460379429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082F03U = N3.frac (47256596230460379429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47256596230460379429 : Int) * 8001610911236605000 = (47256596230460379429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X + frequencyEdge 3) = q11EdgeS000G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082F03LogArgument_exact : q11EdgeS000G018082F03U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082F03LogArgument := by
  have hBridge1 : q11EdgeS000G018082F03U = N3.frac (47256596230460379429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47256596230460379429 : Int) * (47256596230460379429 : Int) * (64025777174820692220250291926025000000 : Int) = (2233185887288762142477913854558646366041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082F03U * q11EdgeS000G018082F03U) = N3.frac (2233185887288762142477913854558646366041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03U ^ 2) = (q11EdgeS000G018082F03U * q11EdgeS000G018082F03U) := pow_two q11EdgeS000G018082F03U
  have hBridge8 : (q11EdgeS000G018082F03U ^ 2) = N3.frac (2233185887288762142477913854558646366041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2233185887288762142477913854558646366041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082F03U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082F03LogArgument = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 = (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082F03U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082F03AtanArgument_exact : q11EdgeS000G018082F03U / q11EdgeS000G018082Y = q11EdgeS000G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G018082F03U = N3.frac (47256596230460379429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47256596230460379429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (47256596230460379429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082F03U / q11EdgeS000G018082Y) = N3.frac (47256596230460379429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082F03AtanArgument = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47256596230460379429 : Int) * 259965838000000000 = (47256596230460379429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082F03U / q11EdgeS000G018082Y) = q11EdgeS000G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082F03LogK : Int := 5
def q11EdgeS000G018082F03LogDown : Rat := ((299621528657 : Rat) / 274877906944)
def q11EdgeS000G018082F03LogUp : Rat := ((1198486114629 : Rat) / 1099511627776)
def q11EdgeS000G018082F03LogY : Rat := ((24743621713 : Rat) / 574499435601)
theorem q11EdgeS000G018082F03LogK_exact : logRed q11EdgeS000G018082F03LogArgument = q11EdgeS000G018082F03LogK := by
  have hBridge1 : q11EdgeS000G018082F03LogArgument = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9295104430251691680851011204769211561 : Int) * 2233253469525689184721913854558646366041 + (-324218231069388494469148986143439912935 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082F03LogArgument.num = (2233253469525689184721913854558646366041 : Int) ∧ q11EdgeS000G018082F03LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (9295104430251691680851011204769211561) (-324218231069388494469148986143439912935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2233253469525689184721913854558646366041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2233253469525689184721913854558646366041 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2233253469525689184721913854558646366041 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2048824869594262151048009341632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2233253469525689184721913854558646366041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082F03LogArgument / pow2z (5 : Int)) = N3.frac (2233253469525689184721913854558646366041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2048824869594262151048009341632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048824869594262151048009341632799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2233253469525689184721913854558646366041 : Int) * 3 ≤ (4 : Int) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1495539069799981050026295802855260901877 rfl
  have hBridge42 : (q11EdgeS000G018082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2048824869594262151048009341632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048824869594262151048009341632799999999 rfl
  have hInt45 : (2 : Int) * 2048824869594262151048009341632800000000 ≤ (2233253469525689184721913854558646366041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2602110669388543252069722880410339098123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2233253469525689184721913854558646366041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G018082F03LogDown_exact : rdn (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK) = q11EdgeS000G018082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogArgument = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2048824869594262151048009341632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2233253469525689184721913854558646366041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK) = N3.frac (2233253469525689184721913854558646366041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2048824869594262151048009341632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198486114628 : Int) * 2048824869594262151048009341632800000000 ≤ (2233253469525689184721913854558646366041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344105929823477976481030496288638754816 rfl
  have hInt18 : (2233253469525689184721913854558646366041 : Int) * 1099511627776 < ((1198486114628 : Int)+1) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704718939770784174566978845344161245183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK)) = N3.frac (1198486114628) 1099511627776 := root129_rdn_cert (1198486114628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F03LogDown = N3.frac (299621528657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198486114628 : Int) * 274877906944 = (299621528657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK)) = q11EdgeS000G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F03LogUp_exact : rup (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK) = q11EdgeS000G018082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogArgument = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2048824869594262151048009341632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2233253469525689184721913854558646366041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (2233253469525689184721913854558646366041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK) = N3.frac (2233253469525689184721913854558646366041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2048824869594262151048009341632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198486114629 : Int)-1) * 2048824869594262151048009341632800000000 < (2233253469525689184721913854558646366041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344105929823477976481030496288638754815 rfl
  have hInt18 : (2233253469525689184721913854558646366041 : Int) * 1099511627776 ≤ (1198486114629 : Int) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704718939770784174566978845344161245184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK)) = N3.frac (1198486114629) 1099511627776 := root129_rup_cert (1198486114629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F03LogUp = N3.frac (1198486114629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198486114629 : Int) * 1099511627776 = (1198486114629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082F03LogArgument / pow2z q11EdgeS000G018082F03LogK)) = q11EdgeS000G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F03LogY_exact : logCoordinate q11EdgeS000G018082F03LogDown = q11EdgeS000G018082F03LogY := by
  have hBridge1 : q11EdgeS000G018082F03LogDown = N3.frac (299621528657) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299621528657 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24743621713 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082F03LogDown - (1 : Rat)) = N3.frac (24743621713) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299621528657 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574499435601 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082F03LogDown + (1 : Rat)) = N3.frac (574499435601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24743621713 : Int) * 274877906944 * (574499435601 : Int) = (24743621713 : Int) * 274877906944 * (574499435601 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082F03LogDown - (1 : Rat)) / (q11EdgeS000G018082F03LogDown + (1 : Rat))) = N3.frac (24743621713) (574499435601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082F03LogDown = ((q11EdgeS000G018082F03LogDown - (1 : Rat)) / (q11EdgeS000G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082F03LogDown = N3.frac (24743621713) (574499435601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt23 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24743621713 : Int) * 574499435601 = (24743621713 : Int) * 574499435601 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082F03LogDown = q11EdgeS000G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082F03LogH0 : Rat := ((2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636 : Rat) / 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655)
def q11EdgeS000G018082F03LogH1 : Rat := ((2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149 : Rat) / 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655)
def q11EdgeS000G018082F03LogH2 : Rat := ((4889013074501114241586385792284737080233688028485020446344824333687456 : Rat) / 24412671588009122332062209403776721446387790228105909796237408938095655)
def q11EdgeS000G018082F03LogH3 : Rat := ((2116387292027741020244549008621613374568286785 : Rat) / 14793334987604958188258944212930383847511171931)
def q11EdgeS000G018082F03LogH4 : Rat := ((44889578245726264370772 : Rat) / 403393957396060334282579)
def q11EdgeS000G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F03LogP1 : Rat := ((612246815476045054369 : Rat) / 330049601505867546231201)
def q11EdgeS000G018082F03LogP2 : Rat := ((374846163060558361894463063259184165988161 : Rat) / 108932739454181964840815861931578281058945902401)
def q11EdgeS000G018082F03LogP3 : Rat := ((229498369627241171265676921443126271913963512593633023855325409 : Rat) / 35953207247795252889037072031016626130134745608665067154458729527013601)
def q11EdgeS000G018082F03LogP4 : Rat := ((140509645961222708191077095611203674234129702666279246177160251493264593317592161921 : Rat) / 11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801)
def q11EdgeS000G018082F03LogP5 : Rat := ((86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849 : Rat) / 3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001)
def q11EdgeS000G018082F03LogP6 : Rat := ((52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281 : Rat) / 1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201)
theorem q11EdgeS000G018082F03LogH6_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 6 0 = q11EdgeS000G018082F03LogH6 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082F03LogH5_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 5 1 = q11EdgeS000G018082F03LogH5 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330049601505867546231201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH6)) = q11EdgeS000G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 5 0 q11EdgeS000G018082F03LogH6 q11EdgeS000G018082F03LogH5 q11EdgeS000G018082F03LogH6_exact hBridge32
theorem q11EdgeS000G018082F03LogH4_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 4 2 = q11EdgeS000G018082F03LogH4 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH4 = N3.frac (44889578245726264370772) (403393957396060334282579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3630545616564543008543211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (1 : Int) * (3630545616564543008543211 : Int) = (612246815476045054369 : Int) * 330049601505867546231201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH5) = N3.frac (612246815476045054369) (3630545616564543008543211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3630545616564543008543211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403393957396060334282579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3630545616564543008543211 + (612246815476045054369 : Int) * 9) * (403393957396060334282579 : Int) = (44889578245726264370772 : Int) * 9 * 3630545616564543008543211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH5)) = N3.frac (44889578245726264370772) (403393957396060334282579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403393957396060334282579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403393957396060334282579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44889578245726264370772 : Int) * 403393957396060334282579 = (44889578245726264370772 : Int) * 403393957396060334282579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH5)) = q11EdgeS000G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 4 1 q11EdgeS000G018082F03LogH5 q11EdgeS000G018082F03LogH4 q11EdgeS000G018082F03LogH5_exact hBridge32
theorem q11EdgeS000G018082F03LogH3_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 3 3 = q11EdgeS000G018082F03LogH3 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH3 = N3.frac (2116387292027741020244549008621613374568286785) (14793334987604958188258944212930383847511171931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH4 = N3.frac (44889578245726264370772) (403393957396060334282579) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403393957396060334282579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (44889578245726264370772 : Int) * (14793334987604958188258944212930383847511171931 : Int) = (3053722369889850493271263917272824923833652 : Int) * 330049601505867546231201 * 403393957396060334282579 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH4) = N3.frac (3053722369889850493271263917272824923833652) (14793334987604958188258944212930383847511171931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14793334987604958188258944212930383847511171931 + (3053722369889850493271263917272824923833652 : Int) * 7) * (14793334987604958188258944212930383847511171931 : Int) = (2116387292027741020244549008621613374568286785 : Int) * 7 * 14793334987604958188258944212930383847511171931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH4)) = N3.frac (2116387292027741020244549008621613374568286785) (14793334987604958188258944212930383847511171931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2116387292027741020244549008621613374568286785 : Int) * 14793334987604958188258944212930383847511171931 = (2116387292027741020244549008621613374568286785 : Int) * 14793334987604958188258944212930383847511171931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH4)) = q11EdgeS000G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 3 2 q11EdgeS000G018082F03LogH4 q11EdgeS000G018082F03LogH3 q11EdgeS000G018082F03LogH4_exact hBridge32
theorem q11EdgeS000G018082F03LogH2_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 2 4 = q11EdgeS000G018082F03LogH2 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH2 = N3.frac (4889013074501114241586385792284737080233688028485020446344824333687456) (24412671588009122332062209403776721446387790228105909796237408938095655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH3 = N3.frac (2116387292027741020244549008621613374568286785) (14793334987604958188258944212930383847511171931) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14793334987604958188258944212930383847511171931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4882534317601824466412441880755344289277558045621181959247481787619131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (2116387292027741020244549008621613374568286785 : Int) * (4882534317601824466412441880755344289277558045621181959247481787619131 : Int) = (1295751379857955034788782305878558191225996572767697419468509213665 : Int) * 330049601505867546231201 * 14793334987604958188258944212930383847511171931 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH3) = N3.frac (1295751379857955034788782305878558191225996572767697419468509213665) (4882534317601824466412441880755344289277558045621181959247481787619131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4882534317601824466412441880755344289277558045621181959247481787619131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24412671588009122332062209403776721446387790228105909796237408938095655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4882534317601824466412441880755344289277558045621181959247481787619131 + (1295751379857955034788782305878558191225996572767697419468509213665 : Int) * 5) * (24412671588009122332062209403776721446387790228105909796237408938095655 : Int) = (4889013074501114241586385792284737080233688028485020446344824333687456 : Int) * 5 * 4882534317601824466412441880755344289277558045621181959247481787619131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH3)) = N3.frac (4889013074501114241586385792284737080233688028485020446344824333687456) (24412671588009122332062209403776721446387790228105909796237408938095655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24412671588009122332062209403776721446387790228105909796237408938095655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24412671588009122332062209403776721446387790228105909796237408938095655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4889013074501114241586385792284737080233688028485020446344824333687456 : Int) * 24412671588009122332062209403776721446387790228105909796237408938095655 = (4889013074501114241586385792284737080233688028485020446344824333687456 : Int) * 24412671588009122332062209403776721446387790228105909796237408938095655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH3)) = q11EdgeS000G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 2 3 q11EdgeS000G018082F03LogH3 q11EdgeS000G018082F03LogH2 q11EdgeS000G018082F03LogH3_exact hBridge32
theorem q11EdgeS000G018082F03LogH1_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 1 5 = q11EdgeS000G018082F03LogH1 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH1 = N3.frac (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149) (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH2 = N3.frac (4889013074501114241586385792284737080233688028485020446344824333687456) (24412671588009122332062209403776721446387790228105909796237408938095655) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24412671588009122332062209403776721446387790228105909796237408938095655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (4889013074501114241586385792284737080233688028485020446344824333687456 : Int) * (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) = (2993282685684055403224040025374653075783871755232299376230033069116940688704639189773295264 : Int) * 330049601505867546231201 * 24412671588009122332062209403776721446387790228105909796237408938095655 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH2) = N3.frac (2993282685684055403224040025374653075783871755232299376230033069116940688704639189773295264) (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 + (2993282685684055403224040025374653075783871755232299376230033069116940688704639189773295264 : Int) * 3) * (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) = (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149 : Int) * 3 * 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH2)) = N3.frac (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149) (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149 : Int) * 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 = (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149 : Int) * 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH2)) = q11EdgeS000G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 1 4 q11EdgeS000G018082F03LogH2 q11EdgeS000G018082F03LogH1 q11EdgeS000G018082F03LogH2_exact hBridge32
theorem q11EdgeS000G018082F03LogH0_exact : hsum (q11EdgeS000G018082F03LogY ^ 2) 0 6 = q11EdgeS000G018082F03LogH0 := by
  have hBridge1 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt2 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge6 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge8 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F03LogH0 = N3.frac (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636) (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F03LogH1 = N3.frac (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149) (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655) := rfl
  have hInt19 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (612246815476045054369 : Int) * (2688790792457692549813775221508160949472517585898698398099952841915982666120856336526201139149 : Int) * (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) = (1646203600163533844855101567502675903969922319366814302932752685763084141853932727534299440539800642314215439391981 : Int) * 330049601505867546231201 * 8057392529316025483231653544448358889190201142430398296171168426540597176296455092009283531655 := rfl
  have hBridge23 : ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH1) = N3.frac (1646203600163533844855101567502675903969922319366814302932752685763084141853932727534299440539800642314215439391981) (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 + (1646203600163533844855101567502675903969922319366814302932752685763084141853932727534299440539800642314215439391981 : Int) * 1) * (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) = (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636 : Int) * 1 * 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH1)) = N3.frac (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636) (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636 : Int) * 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 = (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636 : Int) * 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F03LogY ^ 2) * q11EdgeS000G018082F03LogH1)) = q11EdgeS000G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 0 5 q11EdgeS000G018082F03LogH1 q11EdgeS000G018082F03LogH0 q11EdgeS000G018082F03LogH1_exact hBridge32
theorem q11EdgeS000G018082F03LogP0_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F03LogP0 := by
  have hBridge1 : q11EdgeS000G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082F03LogP1_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F03LogP1 := by
  have hBridge1 : q11EdgeS000G018082F03LogP1 = N3.frac (612246815476045054369) (330049601505867546231201) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (612246815476045054369 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 1 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP0 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612246815476045054369 : Int) * 330049601505867546231201 = (612246815476045054369 : Int) * 330049601505867546231201 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP0 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 0 q11EdgeS000G018082F03LogP0 q11EdgeS000G018082F03LogP1 q11EdgeS000G018082F03LogP0_exact hBridge19
theorem q11EdgeS000G018082F03LogP2_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F03LogP2 := by
  have hBridge1 : q11EdgeS000G018082F03LogP2 = N3.frac (374846163060558361894463063259184165988161) (108932739454181964840815861931578281058945902401) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP1 = N3.frac (612246815476045054369) (330049601505867546231201) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108932739454181964840815861931578281058945902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (612246815476045054369 : Int) * (612246815476045054369 : Int) * (108932739454181964840815861931578281058945902401 : Int) = (374846163060558361894463063259184165988161 : Int) * 330049601505867546231201 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP1 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (374846163060558361894463063259184165988161) (108932739454181964840815861931578281058945902401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108932739454181964840815861931578281058945902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108932739454181964840815861931578281058945902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374846163060558361894463063259184165988161 : Int) * 108932739454181964840815861931578281058945902401 = (374846163060558361894463063259184165988161 : Int) * 108932739454181964840815861931578281058945902401 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP1 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 1 q11EdgeS000G018082F03LogP1 q11EdgeS000G018082F03LogP2 q11EdgeS000G018082F03LogP1_exact hBridge19
theorem q11EdgeS000G018082F03LogP3_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F03LogP3 := by
  have hBridge1 : q11EdgeS000G018082F03LogP3 = N3.frac (229498369627241171265676921443126271913963512593633023855325409) (35953207247795252889037072031016626130134745608665067154458729527013601) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP2 = N3.frac (374846163060558361894463063259184165988161) (108932739454181964840815861931578281058945902401) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (108932739454181964840815861931578281058945902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35953207247795252889037072031016626130134745608665067154458729527013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (374846163060558361894463063259184165988161 : Int) * (612246815476045054369 : Int) * (35953207247795252889037072031016626130134745608665067154458729527013601 : Int) = (229498369627241171265676921443126271913963512593633023855325409 : Int) * 108932739454181964840815861931578281058945902401 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP2 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (229498369627241171265676921443126271913963512593633023855325409) (35953207247795252889037072031016626130134745608665067154458729527013601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35953207247795252889037072031016626130134745608665067154458729527013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35953207247795252889037072031016626130134745608665067154458729527013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229498369627241171265676921443126271913963512593633023855325409 : Int) * 35953207247795252889037072031016626130134745608665067154458729527013601 = (229498369627241171265676921443126271913963512593633023855325409 : Int) * 35953207247795252889037072031016626130134745608665067154458729527013601 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP2 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 2 q11EdgeS000G018082F03LogP2 q11EdgeS000G018082F03LogP3 q11EdgeS000G018082F03LogP2_exact hBridge19
theorem q11EdgeS000G018082F03LogP4_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F03LogP4 := by
  have hBridge1 : q11EdgeS000G018082F03LogP4 = N3.frac (140509645961222708191077095611203674234129702666279246177160251493264593317592161921) (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP3 = N3.frac (229498369627241171265676921443126271913963512593633023855325409) (35953207247795252889037072031016626130134745608665067154458729527013601) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (35953207247795252889037072031016626130134745608665067154458729527013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229498369627241171265676921443126271913963512593633023855325409 : Int) * (612246815476045054369 : Int) * (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 : Int) = (140509645961222708191077095611203674234129702666279246177160251493264593317592161921 : Int) * 35953207247795252889037072031016626130134745608665067154458729527013601 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP3 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (140509645961222708191077095611203674234129702666279246177160251493264593317592161921) (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140509645961222708191077095611203674234129702666279246177160251493264593317592161921 : Int) * 11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 = (140509645961222708191077095611203674234129702666279246177160251493264593317592161921 : Int) * 11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP3 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 3 q11EdgeS000G018082F03LogP3 q11EdgeS000G018082F03LogP4 q11EdgeS000G018082F03LogP3_exact hBridge19
theorem q11EdgeS000G018082F03LogP5_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F03LogP5 := by
  have hBridge1 : q11EdgeS000G018082F03LogP5 = N3.frac (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849) (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP4 = N3.frac (140509645961222708191077095611203674234129702666279246177160251493264593317592161921) (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140509645961222708191077095611203674234129702666279246177160251493264593317592161921 : Int) * (612246815476045054369 : Int) * (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 : Int) = (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849 : Int) * 11866341724992692075304798856369401273171023500670222945270266228177970386909324771868217564801 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP4 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849) (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849 : Int) * 3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 = (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849 : Int) * 3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP4 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 4 q11EdgeS000G018082F03LogP4 q11EdgeS000G018082F03LogP5 q11EdgeS000G018082F03LogP4_exact hBridge19
theorem q11EdgeS000G018082F03LogP6_exact : (q11EdgeS000G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F03LogP6 := by
  have hBridge1 : q11EdgeS000G018082F03LogP6 = N3.frac (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281) (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201) := rfl
  have hBridge2 : q11EdgeS000G018082F03LogP5 = N3.frac (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849) (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001) := rfl
  have hBridge3 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hInt4 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge8 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge10 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge9.trans hBridge8
  have hInt11 : (3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86026583283425138646640568593948645487049539140645315113733997730692828539102941368272366420850696482849 : Int) * (612246815476045054369 : Int) * (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 : Int) = (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281 : Int) * 3916481357666286918533180897158098398816728603097593556018285046749132181973735017241986810129569545881681617545556001 * 330049601505867546231201 := rfl
  have hBridge15 : (q11EdgeS000G018082F03LogP5 * (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281) (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281 : Int) * 1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 = (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281 : Int) * 1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 := rfl
  have hBridge19 : (q11EdgeS000G018082F03LogP5 * (q11EdgeS000G018082F03LogY ^ 2)) = q11EdgeS000G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03LogY ^ 2) 5 q11EdgeS000G018082F03LogP5 q11EdgeS000G018082F03LogP6 q11EdgeS000G018082F03LogP5_exact hBridge19
def q11EdgeS000G018082F03LogPositive : QI := ⟨((3905387220625 : Rat) / 1099511627776), ((3905387220627 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F03LogPositive_exact : logPos q11EdgeS000G018082F03LogArgument q11EdgeS000G018082F03LogK = q11EdgeS000G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082F03LogArgument q11EdgeS000G018082F03LogK q11EdgeS000G018082F03LogDown q11EdgeS000G018082F03LogUp q11EdgeS000G018082F03LogY q11EdgeS000G018082F03LogH0 q11EdgeS000G018082F03LogP6 q11EdgeS000G018082F03LogPositive
    q11EdgeS000G018082F03LogDown_exact q11EdgeS000G018082F03LogUp_exact q11EdgeS000G018082F03LogY_exact q11EdgeS000G018082F03LogH0_exact q11EdgeS000G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03LogDown = N3.frac (299621528657) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G018082F03LogUp = N3.frac (1198486114629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F03LogY = N3.frac (24743621713) (574499435601) := rfl
  have hBridge7 : q11EdgeS000G018082F03LogH0 = N3.frac (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636) (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655) := rfl
  have hBridge8 : q11EdgeS000G018082F03LogP6 = N3.frac (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281) (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299621528657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299621528656 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574499435601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574499435600 rfl
  have hInt15 : (0 : Int) * 574499435601 ≤ (24743621713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24743621713 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24743621713 : Int) * (2660985397077271935318002624329174428186933788620201944932632475787025676840069067891846331010000603401480745871559636 : Int) * (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) = (65842416049097112597540061295142342440650574114996181155079915250132795301148454216708360011638436150467980639898958118503976468 : Int) * 574499435601 * 2659339193477108401473147522761671752282963866300835130629699723101262592698215135164312031569460802759166530432167655 := rfl
  have hBridge21 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0) = N3.frac (65842416049097112597540061295142342440650574114996181155079915250132795301148454216708360011638436150467980639898958118503976468) (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (65842416049097112597540061295142342440650574114996181155079915250132795301148454216708360011638436150467980639898958118503976468 : Int) * (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) = (131684832098194225195080122590284684881301148229992362310159830500265590602296908433416720023276872300935961279797916237007952936 : Int) * 1 * 1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) = N3.frac (131684832098194225195080122590284684881301148229992362310159830500265590602296908433416720023276872300935961279797916237007952936) (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (742616992940140432907414704532473201271000347055224164987701995691215227951506185199724050745895815341318241470143146058347850492094560261586723762742801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24743621713 : Int) * (52669501661561812943676525235015459028517560911354335568659895438896550384718268991792152959825826436570162118344369281017281 : Int) * (742616992940140432907414704532473201271000347055224164987701995691215227951506185199724050745895815341318241470143146058347850492094560261586723762742801 : Int) = (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 574499435601 * 1292633111402917102876283117151937752319435715217445427325820248836967539229152930538570746361508252445978091780212652251677230089593638987201 := rfl
  have hBridge31 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) = N3.frac (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353) (742616992940140432907414704532473201271000347055224164987701995691215227951506185199724050745895815341318241470143146058347850492094560261586723762742801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574499435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24743621713 : Int) * (24743621713 : Int) * (330049601505867546231201 : Int) = (612246815476045054369 : Int) * 574499435601 * 574499435601 := rfl
  have hBridge36 : (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) = N3.frac (612246815476045054369) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082F03LogY ^ 2) = (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogY) := pow_two q11EdgeS000G018082F03LogY
  have hBridge38 : (q11EdgeS000G018082F03LogY ^ 2) = N3.frac (612246815476045054369) (330049601505867546231201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 330049601505867546231201 - (612246815476045054369 : Int) * 1) * (330049601505867546231201 : Int) = (329437354690391501176832 : Int) * 1 * 330049601505867546231201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2)) = N3.frac (329437354690391501176832) (330049601505867546231201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (742616992940140432907414704532473201271000347055224164987701995691215227951506185199724050745895815341318241470143146058347850492094560261586723762742801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (330049601505867546231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (741239427607622027536139724330826488038756019903889548256058853225802667977319956080780421635459989129952948137546292588143868079166140554413933730988032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329437354690391501176832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 330049601505867546231201 * (741239427607622027536139724330826488038756019903889548256058853225802667977319956080780421635459989129952948137546292588143868079166140554413933730988032 : Int) = (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 742616992940140432907414704532473201271000347055224164987701995691215227951506185199724050745895815341318241470143146058347850492094560261586723762742801 * (329437354690391501176832 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))) = N3.frac (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353) (741239427607622027536139724330826488038756019903889548256058853225802667977319956080780421635459989129952948137546292588143868079166140554413933730988032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (741239427607622027536139724330826488038756019903889548256058853225802667977319956080780421635459989129952948137546292588143868079166140554413933730988032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * (370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 : Int) = (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 1 * 741239427607622027536139724330826488038756019903889548256058853225802667977319956080780421635459989129952948137546292588143868079166140554413933730988032 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2)))) = N3.frac (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353) (370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G018082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G018082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G018082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198486114629 : Int) * 274877906944 - (299621528657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198486114628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299621528657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1198486114628 : Int) = (1 : Int) * 1099511627776 * (299621528657 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) / q11EdgeS000G018082F03LogDown) = N3.frac (1) (1198486114628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((131684832098194225195080122590284684881301148229992362310159830500265590602296908433416720023276872300935961279797916237007952936 : Int) * 370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 - (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655) * (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) = (159724278267339742297825951943671033480597413924958246553202708484367382719859902858167537116692240309229210699948768843502276000552983980109579638882731 : Int) * 1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 * 370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) = N3.frac (159724278267339742297825951943671033480597413924958246553202708484367382719859902858167537116692240309229210699948768843502276000552983980109579638882731) (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((159724278267339742297825951943671033480597413924958246553202708484367382719859902858167537116692240309229210699948768843502276000552983980109579638882731 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) * (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Int) = (125543108374471205453923597917006516938682789834642949147766154386110220069176837738159834091955876954197702689818698525890521610221790731545528200517385845814701752511 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogK : Rat) * L2.lo)) = N3.frac (125543108374471205453923597917006516938682789834642949147766154386110220069176837738159834091955876954197702689818698525890521610221790731545528200517385845814701752511) (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((131684832098194225195080122590284684881301148229992362310159830500265590602296908433416720023276872300935961279797916237007952936 : Int) * 370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 + (1303234224925910452244798915853520939908689006367987205813381191094190348860113464013082934759763535714086880639395811353069392879822353 : Int) * 1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655) * (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) = (159724278267339755330168201202775555928586572460167645640092772164239440853671813800071025717826880440058558297584125984371082394511097510803508437106261 : Int) * 1527788865724217317359818568783591722521787424437306606221715598649781340875618538871973190534108925413033555262449708412507685655 * 370619713803811013768069862165413244019378009951944774128029426612901333988659978040390210817729994564976474068773146294071934039583070277206966865494016 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) = N3.frac (159724278267339755330168201202775555928586572460167645640092772164239440853671813800071025717826880440058558297584125984371082394511097510803508437106261) (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198486114628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((159724278267339755330168201202775555928586572460167645640092772164239440853671813800071025717826880440058558297584125984371082394511097510803508437106261 : Int) * 1198486114628 + (1 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) * (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) = (159724278268885954778289668395193997177200225664302738220366827579977065605143300874821735768405326393021335732287268603635749291245913462996051682049621 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 * 1198486114628 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) / q11EdgeS000G018082F03LogDown)) = N3.frac (159724278268885954778289668395193997177200225664302738220366827579977065605143300874821735768405326393021335732287268603635749291245913462996051682049621) (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((159724278268885954778289668395193997177200225664302738220366827579977065605143300874821735768405326393021335732287268603635749291245913462996051682049621 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080) * (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Int) = (125543108374500697116706824107509031568825088691253816128655447472055507816340307695167752106509511321850631620154348962754571238334817505765771089810226169395065487169 : Int) * 1853098569019055068840349310827066220096890049759723870640147133064506669943299890201951054088649972824882370343865731470359670197915351386034834327470080 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) / q11EdgeS000G018082F03LogDown)) + ((q11EdgeS000G018082F03LogK : Rat) * L2.hi)) = N3.frac (125543108374500697116706824107509031568825088691253816128655447472055507816340307695167752106509511321850631620154348962754571238334817505765771089810226169395065487169) (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905387220625 : Int) * 35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 ≤ (125543108374471205453923597917006516938682789834642949147766154386110220069176837738159834091955876954197702689818698525890521610221790731545528200517385845814701752511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5673324655654051831871138746817225320786995219098715187973713830665176376688921682342422920896101358176693297973025920070584909380484281859708719985280775329505345536 rfl
  have hInt114 : (125543108374471205453923597917006516938682789834642949147766154386110220069176837738159834091955876954197702689818698525890521610221790731545528200517385845814701752511 : Int) * 1099511627776 < ((3905387220625 : Int)+1) * 35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29671725565198896716261744531592088264435059257824728999956338603579106726172480642371304154464196280237353377592040064090022813815838185677881961614719224670494654463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogK : Rat) * L2.lo))) = N3.frac (3905387220625) 1099511627776 := root129_rdn_cert (3905387220625 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905387220627 : Int)-1) * 35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 < (125543108374500697116706824107509031568825088691253816128655447472055507816340307695167752106509511321850631620154348962754571238334817505765771089810226169395065487169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2754700587407010631953587877421522078442913510372595977689259956835672468076194060249277480344132527156164502524683357711497019353854150782343760681567019305632006143 rfl
  have hInt118 : (125543108374500697116706824107509031568825088691253816128655447472055507816340307695167752106509511321850631620154348962754571238334817505765771089810226169395065487169 : Int) * 1099511627776 ≤ (3905387220627 : Int) * 35345050220852948548132883278409313585222054476923444187930052434244283102861402324713727075360297638414046675565065984160607723196322467537590681600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32590349633445937916179295400987791506779140966550848210240792477408610634785208264464449595016165111257882173040382626449110703842468316755246920918432980694367993856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) / q11EdgeS000G018082F03LogDown)) + ((q11EdgeS000G018082F03LogK : Rat) * L2.hi))) = N3.frac (3905387220627) 1099511627776 := root129_rup_cert (3905387220627 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082F03LogPositive.lo = N3.frac (3905387220625) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G018082F03LogPositive.hi = N3.frac (3905387220627) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905387220625 : Int) * 1099511627776 = (3905387220625 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogK : Rat) * L2.lo))) = q11EdgeS000G018082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905387220627 : Int) * 1099511627776 = (3905387220627 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082F03LogY * q11EdgeS000G018082F03LogP6) / ((1 : Rat) - (q11EdgeS000G018082F03LogY ^ 2))))) + ((q11EdgeS000G018082F03LogUp - q11EdgeS000G018082F03LogDown) / q11EdgeS000G018082F03LogDown)) + ((q11EdgeS000G018082F03LogK : Rat) * L2.hi))) = q11EdgeS000G018082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082F03LogValue : QI := ⟨((3905387220625 : Rat) / 1099511627776), ((3905387220627 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F03LogValue_exact : logI q11EdgeS000G018082F03LogArgument = q11EdgeS000G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082F03LogArgument q11EdgeS000G018082F03LogK q11EdgeS000G018082F03LogPositive q11EdgeS000G018082F03LogValue q11EdgeS000G018082F03LogK_exact q11EdgeS000G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03LogArgument = N3.frac (2233253469525689184721913854558646366041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (2233253469525689184721913854558646366041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233253469525689184721913854558646366040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F03LogPositive.lo = N3.frac (3905387220625) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082F03LogPositive.hi = N3.frac (3905387220627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082F03LogValue.lo = N3.frac (3905387220625) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082F03LogValue.hi = N3.frac (3905387220627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905387220625 : Int) * 1099511627776 = (3905387220625 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082F03LogPositive.lo = q11EdgeS000G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905387220627 : Int) * 1099511627776 = (3905387220627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082F03LogPositive.hi = q11EdgeS000G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082F03AtanMagnitude : Rat := ((47256596230460379429 : Rat) / 259965838000000000)
def q11EdgeS000G018082F03AtanReduced : Rat := ((259965838000000000 : Rat) / 47256596230460379429)
def q11EdgeS000G018082F03AtanRatio : Rat := ((259965838000000000 : Rat) / 47256596230460379429)
def q11EdgeS000G018082F03AtanDown : Rat := ((3024291681 : Rat) / 549755813888)
def q11EdgeS000G018082F03AtanUp : Rat := ((6048583363 : Rat) / 1099511627776)
def q11EdgeS000G018082F03AtanIndex : Nat := 0
theorem q11EdgeS000G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082F03AtanArgument = q11EdgeS000G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082F03AtanArgument = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (47256596230460379429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47256596230460379429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082F03AtanMagnitude = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47256596230460379429 : Int) * 259965838000000000 = (47256596230460379429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082F03AtanArgument = q11EdgeS000G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082F03AtanMagnitude = q11EdgeS000G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G018082F03AtanMagnitude = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (47256596230460379429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46996630392460379428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (47256596230460379429 : Int) = (259965838000000000 : Int) * 1 * (47256596230460379429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082F03AtanMagnitude) = N3.frac (259965838000000000) (47256596230460379429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082F03AtanReduced = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hInt14 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 47256596230460379429 = (259965838000000000 : Int) * 47256596230460379429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082F03AtanMagnitude) = q11EdgeS000G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082F03AtanIndex_exact : atIdx q11EdgeS000G018082F03AtanReduced = q11EdgeS000G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G018082F03AtanReduced = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (47256596230460379429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47256596230460379428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 47256596230460379429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45176869526460379428 rfl
  have hBridge13 : q11EdgeS000G018082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082F03AtanIndex]
theorem q11EdgeS000G018082F03AtanRatio_exact : (q11EdgeS000G018082F03AtanReduced - (q11EdgeS000G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082F03AtanReduced * ((q11EdgeS000G018082F03AtanIndex : Rat) / 4)) = q11EdgeS000G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G018082F03AtanReduced = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 47256596230460379429) * (47256596230460379429 : Int) = (259965838000000000 : Int) * 47256596230460379429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082F03AtanReduced - ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (47256596230460379429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 47256596230460379429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082F03AtanReduced * ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082F03AtanReduced * ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (47256596230460379429 : Int) = (259965838000000000 : Int) * 47256596230460379429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F03AtanReduced - ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F03AtanReduced * ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (47256596230460379429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082F03AtanRatio = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hInt35 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47256596230460379429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 47256596230460379429 = (259965838000000000 : Int) * 47256596230460379429 := rfl
  have hBridge38 : ((q11EdgeS000G018082F03AtanReduced - ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F03AtanReduced * ((q11EdgeS000G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082F03AtanDown_exact : rdn q11EdgeS000G018082F03AtanRatio = q11EdgeS000G018082F03AtanDown := by
  have hBridge1 : q11EdgeS000G018082F03AtanRatio = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hInt2 : 0 < (47256596230460379429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6048583362 : Int) * 47256596230460379429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1217347673543539702 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((6048583362 : Int)+1) * 47256596230460379429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46039248556916839726 rfl
  have hBridge5 : (rdn q11EdgeS000G018082F03AtanRatio) = N3.frac (6048583362) 1099511627776 := root129_rdn_cert (6048583362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6048583362 : Int) * 549755813888 = (3024291681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082F03AtanRatio) = q11EdgeS000G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082F03AtanUp_exact : rup q11EdgeS000G018082F03AtanRatio = q11EdgeS000G018082F03AtanUp := by
  have hBridge1 : q11EdgeS000G018082F03AtanRatio = N3.frac (259965838000000000) (47256596230460379429) := rfl
  have hInt2 : 0 < (47256596230460379429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6048583363 : Int)-1) * 47256596230460379429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1217347673543539701 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (6048583363 : Int) * 47256596230460379429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46039248556916839727 rfl
  have hBridge5 : (rup q11EdgeS000G018082F03AtanRatio) = N3.frac (6048583363) 1099511627776 := root129_rup_cert (6048583363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F03AtanUp = N3.frac (6048583363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6048583363 : Int) * 1099511627776 = (6048583363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082F03AtanRatio) = q11EdgeS000G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082F03AtanH0 : Rat := ((970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G018082F03AtanH1 : Rat := ((3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G018082F03AtanH2 : Rat := ((2125691925485999622773317592837654384825281326860183462517888544295280413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G018082F03AtanH3 : Rat := ((1004758726028286631133114694954186254131356448391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G018082F03AtanH4 : Rat := ((3324463686878684338190135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F03AtanP1 : Rat := ((9146340171765805761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082F03AtanP2 : Rat := ((83655538537656949231621508725580789121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082F03AtanP3 : Rat := ((765142012717674244326182595887666861596843616070787926081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082F03AtanP4 : Rat := ((6998249128025406983894962906674739014757418163932801288539510477453071952641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082F03AtanP5 : Rat := ((64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082F03AtanP6 : Rat := ((585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082F03AtanH6_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 6 0 = q11EdgeS000G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082F03AtanH5_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 5 1 = q11EdgeS000G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9146340171765805761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH6)) = q11EdgeS000G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 5 0 q11EdgeS000G018082F03AtanH6 q11EdgeS000G018082F03AtanH5 q11EdgeS000G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2e2b0db346ed620 : q11EdgeS000G018082F03AtanH4 = N3.frac (3324463686878684338190135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanH4_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 4 2 = q11EdgeS000G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH4 = N3.frac (3324463686878684338190135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2e2b0db346ed620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9146340171765805761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-9146340171765805761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH5) = N3.frac (-9146340171765805761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-9146340171765805761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324463686878684338190135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH5)) = N3.frac (3324463686878684338190135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324463686878684338190135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324463686878684338190135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH5)) = q11EdgeS000G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 4 1 q11EdgeS000G018082F03AtanH5 q11EdgeS000G018082F03AtanH4 q11EdgeS000G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_830f3f87fd4b2441 : q11EdgeS000G018082F03AtanH3 = N3.frac (1004758726028286631133114694954186254131356448391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanH3_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 3 3 = q11EdgeS000G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH3 = N3.frac (1004758726028286631133114694954186254131356448391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_830f3f87fd4b2441
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH4 = N3.frac (3324463686878684338190135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e2e2b0db346ed620
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9146340171765805761 : Int) * (3324463686878684338190135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-3378519529875018845518219751188840299596415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH4) = N3.frac (-3378519529875018845518219751188840299596415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-3378519529875018845518219751188840299596415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004758726028286631133114694954186254131356448391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH4)) = N3.frac (1004758726028286631133114694954186254131356448391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004758726028286631133114694954186254131356448391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004758726028286631133114694954186254131356448391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH4)) = q11EdgeS000G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 3 2 q11EdgeS000G018082F03AtanH4 q11EdgeS000G018082F03AtanH3 q11EdgeS000G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2af3d52c272c1a9c : q11EdgeS000G018082F03AtanH2 = N3.frac (2125691925485999622773317592837654384825281326860183462517888544295280413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanH2_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 2 4 = q11EdgeS000G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH2 = N3.frac (2125691925485999622773317592837654384825281326860183462517888544295280413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2af3d52c272c1a9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH3 = N3.frac (1004758726028286631133114694954186254131356448391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_830f3f87fd4b2441
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9146340171765805761 : Int) * (1004758726028286631133114694954186254131356448391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-9189865098804751317442548733890905932047313659119294433783326980551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH3) = N3.frac (-9189865098804751317442548733890905932047313659119294433783326980551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-9189865098804751317442548733890905932047313659119294433783326980551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125691925485999622773317592837654384825281326860183462517888544295280413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH3)) = N3.frac (2125691925485999622773317592837654384825281326860183462517888544295280413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125691925485999622773317592837654384825281326860183462517888544295280413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125691925485999622773317592837654384825281326860183462517888544295280413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH3)) = q11EdgeS000G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 2 3 q11EdgeS000G018082F03AtanH3 q11EdgeS000G018082F03AtanH2 q11EdgeS000G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ed758df7b90ac8d : q11EdgeS000G018082F03AtanH1 = N3.frac (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanH1_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 1 5 = q11EdgeS000G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH1 = N3.frac (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5ed758df7b90ac8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH2 = N3.frac (2125691925485999622773317592837654384825281326860183462517888544295280413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2af3d52c272c1a9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9146340171765805761 : Int) * (2125691925485999622773317592837654384825281326860183462517888544295280413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-19442301450870804170510802362275693591019491481863588722212489335901762739908600048385859293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH2) = N3.frac (-19442301450870804170510802362275693591019491481863588722212489335901762739908600048385859293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-19442301450870804170510802362275693591019491481863588722212489335901762739908600048385859293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH2)) = N3.frac (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH2)) = q11EdgeS000G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 1 4 q11EdgeS000G018082F03AtanH2 q11EdgeS000G018082F03AtanH1 q11EdgeS000G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60e39e41143a9552 : q11EdgeS000G018082F03AtanH0 = N3.frac (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanH0_exact : hsum (-q11EdgeS000G018082F03AtanDown ^ 2) 0 6 = q11EdgeS000G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge8 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (-9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F03AtanH0 = N3.frac (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_60e39e41143a9552
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F03AtanH1 = N3.frac (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5ed758df7b90ac8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9146340171765805761 : Int) * (3212265926336078566189376580386966157770950539600989239037001405545877429186571726382825168479081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-9793492294814057996267382666258787898632262343379894343338447837160420894181159706619666844944581576313308945928547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH1) = N3.frac (-9793492294814057996267382666258787898632262343379894343338447837160420894181159706619666844944581576313308945928547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-9793492294814057996267382666258787898632262343379894343338447837160420894181159706619666844944581576313308945928547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH1)) = N3.frac (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F03AtanDown ^ 2)) * q11EdgeS000G018082F03AtanH1)) = q11EdgeS000G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F03AtanDown ^ 2) 0 5 q11EdgeS000G018082F03AtanH1 q11EdgeS000G018082F03AtanH0 q11EdgeS000G018082F03AtanH1_exact hBridge33
theorem q11EdgeS000G018082F03AtanP0_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e76fc4bb9bf2a0c : q11EdgeS000G018082F03AtanP1 = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP1_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP1 = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e76fc4bb9bf2a0c
  have hBridge2 : q11EdgeS000G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP0 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9146340171765805761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (9146340171765805761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP0 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 0 q11EdgeS000G018082F03AtanP0 q11EdgeS000G018082F03AtanP1 q11EdgeS000G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c71f4088635c3a2 : q11EdgeS000G018082F03AtanP2 = N3.frac (83655538537656949231621508725580789121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP2_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP2 = N3.frac (83655538537656949231621508725580789121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c71f4088635c3a2
  have hBridge2 : q11EdgeS000G018082F03AtanP1 = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e76fc4bb9bf2a0c
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9146340171765805761 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (83655538537656949231621508725580789121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP1 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (83655538537656949231621508725580789121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83655538537656949231621508725580789121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (83655538537656949231621508725580789121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP1 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 1 q11EdgeS000G018082F03AtanP1 q11EdgeS000G018082F03AtanP2 q11EdgeS000G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1dcf13c7a4a36919 : q11EdgeS000G018082F03AtanP3 = N3.frac (765142012717674244326182595887666861596843616070787926081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP3_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP3 = N3.frac (765142012717674244326182595887666861596843616070787926081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1dcf13c7a4a36919
  have hBridge2 : q11EdgeS000G018082F03AtanP2 = N3.frac (83655538537656949231621508725580789121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c71f4088635c3a2
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83655538537656949231621508725580789121 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (765142012717674244326182595887666861596843616070787926081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP2 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (765142012717674244326182595887666861596843616070787926081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (765142012717674244326182595887666861596843616070787926081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (765142012717674244326182595887666861596843616070787926081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP2 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 2 q11EdgeS000G018082F03AtanP2 q11EdgeS000G018082F03AtanP3 q11EdgeS000G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9abb3d295a43bf68 : q11EdgeS000G018082F03AtanP4 = N3.frac (6998249128025406983894962906674739014757418163932801288539510477453071952641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP4_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP4 = N3.frac (6998249128025406983894962906674739014757418163932801288539510477453071952641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9abb3d295a43bf68
  have hBridge2 : q11EdgeS000G018082F03AtanP3 = N3.frac (765142012717674244326182595887666861596843616070787926081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1dcf13c7a4a36919
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (765142012717674244326182595887666861596843616070787926081 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6998249128025406983894962906674739014757418163932801288539510477453071952641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP3 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (6998249128025406983894962906674739014757418163932801288539510477453071952641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6998249128025406983894962906674739014757418163932801288539510477453071952641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6998249128025406983894962906674739014757418163932801288539510477453071952641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP3 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 3 q11EdgeS000G018082F03AtanP3 q11EdgeS000G018082F03AtanP4 q11EdgeS000G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6bab027b83574d5e : q11EdgeS000G018082F03AtanP5 = N3.frac (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP5_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP5 = N3.frac (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6bab027b83574d5e
  have hBridge2 : q11EdgeS000G018082F03AtanP4 = N3.frac (6998249128025406983894962906674739014757418163932801288539510477453071952641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9abb3d295a43bf68
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6998249128025406983894962906674739014757418163932801288539510477453071952641 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP4 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP4 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 4 q11EdgeS000G018082F03AtanP4 q11EdgeS000G018082F03AtanP5 q11EdgeS000G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_de95d3c1243ef669 : q11EdgeS000G018082F03AtanP6 = N3.frac (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanP6_exact : (q11EdgeS000G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G018082F03AtanP6 = N3.frac (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de95d3c1243ef669
  have hBridge2 : q11EdgeS000G018082F03AtanP5 = N3.frac (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6bab027b83574d5e
  have hBridge3 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3024291681 : Int) * (3024291681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (9146340171765805761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F03AtanDown ^ 2) = (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanDown) := pow_two q11EdgeS000G018082F03AtanDown
  have hBridge10 : (q11EdgeS000G018082F03AtanDown ^ 2) = N3.frac (9146340171765805761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64008367131683801304577532500510486294429556063696338617355268244236202167547210950090996964801 : Int) * (9146340171765805761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F03AtanP5 * (q11EdgeS000G018082F03AtanDown ^ 2)) = N3.frac (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F03AtanP5 * (q11EdgeS000G018082F03AtanDown ^ 2)) = q11EdgeS000G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F03AtanDown ^ 2) 5 q11EdgeS000G018082F03AtanP5 q11EdgeS000G018082F03AtanP6 q11EdgeS000G018082F03AtanP5_exact hBridge19
def q11EdgeS000G018082F03AtanSeries : QI := ⟨((11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Rat) / (5005 * 2 ^ 507)), ((11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082F03AtanShifted : QI := ⟨((11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Rat) / (5005 * 2 ^ 507)), ((11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082F03AtanPositive : QI := ⟨((62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G018082F03AtanValue : QI := ⟨((860530151915 : Rat) / 549755813888), ((215132537979 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4d69c00920d5535d : q11EdgeS000G018082F03AtanSeries.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b080c15c62666c7c : q11EdgeS000G018082F03AtanSeries.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanSeries_exact : atser q11EdgeS000G018082F03AtanRatio = q11EdgeS000G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082F03AtanRatio q11EdgeS000G018082F03AtanDown q11EdgeS000G018082F03AtanUp q11EdgeS000G018082F03AtanH0 q11EdgeS000G018082F03AtanP6 q11EdgeS000G018082F03AtanSeries
    q11EdgeS000G018082F03AtanDown_exact q11EdgeS000G018082F03AtanUp_exact q11EdgeS000G018082F03AtanH0_exact q11EdgeS000G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03AtanDown = N3.frac (3024291681) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082F03AtanUp = N3.frac (6048583363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F03AtanH0 = N3.frac (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_60e39e41143a9552
  have hBridge7 : q11EdgeS000G018082F03AtanP6 = N3.frac (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de95d3c1243ef669
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3024291681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3024291681 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3024291681 : Int) * (970855639186865153732559280684872385369266143361925226003902611032777424028797088305540900853519376807899000372214017693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (2936150633044773888902165131414603537618897710444423833147647540080607581814900538599469732656544450852433281913902757260526711933 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) = N3.frac (2936150633044773888902165131414603537618897710444423833147647540080607581814900538599469732656544450852433281913902757260526711933) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3024291681 : Int) * (585442299625653575043686192362901928861541648000268152883786226788515654102650766716496703029660428270849120018561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) = N3.frac (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat)) = N3.frac (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2936150633044773888902165131414603537618897710444423833147647540080607581814900538599469732656544450852433281913902757260526711933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) - ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat))) = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2936150633044773888902165131414603537618897710444423833147647540080607581814900538599469732656544450852433281913902757260526711933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1770548276463373521192529363137690036474814206882241260535670845458887239040920233828972664436529529474426208478304597891041 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (11536162009338413127564619392709376513568711695251501404952370737461301057254208202655651574472240540831788147049271949061132463856960904309354965359044961 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) + ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat))) = N3.frac (11536162009338413127564619392709376513568711695251501404952370737461301057254208202655651574472240540831788147049271949061132463856960904309354965359044961) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6048583363 : Int) * 549755813888 - (3024291681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082F03AtanUp - q11EdgeS000G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((11536162009338413127564619392709376513568711695251501404952370737461301057254208202655651574472240540831788147049271949061132463856960904309354965359044961 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) + ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F03AtanUp - q11EdgeS000G018082F03AtanDown)) = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082F03AtanSeries.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d69c00920d5535d
  have hBridge52 : q11EdgeS000G018082F03AtanSeries.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b080c15c62666c7c
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) - ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat))) = q11EdgeS000G018082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanH0) + ((q11EdgeS000G018082F03AtanDown * q11EdgeS000G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F03AtanUp - q11EdgeS000G018082F03AtanDown)) = q11EdgeS000G018082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2b283f90e2460738 : q11EdgeS000G018082F03AtanShifted.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_479ed158f2723c64 : q11EdgeS000G018082F03AtanShifted.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanShifted_exact : atanS q11EdgeS000G018082F03AtanReduced = q11EdgeS000G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082F03AtanReduced q11EdgeS000G018082F03AtanRatio q11EdgeS000G018082F03AtanIndex q11EdgeS000G018082F03AtanSeries q11EdgeS000G018082F03AtanShifted
    q11EdgeS000G018082F03AtanIndex_exact q11EdgeS000G018082F03AtanRatio_exact q11EdgeS000G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03AtanSeries.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d69c00920d5535d
  have hBridge5 : q11EdgeS000G018082F03AtanSeries.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b080c15c62666c7c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082F03AtanSeries.lo) = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082F03AtanSeries.hi) = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082F03AtanShifted.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b283f90e2460738
  have hBridge17 : q11EdgeS000G018082F03AtanShifted.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_479ed158f2723c64
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082F03AtanSeries.lo) = q11EdgeS000G018082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082F03AtanSeries.hi) = q11EdgeS000G018082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fcdf9a9dc2684703 : q11EdgeS000G018082F03AtanPositive.lo = N3.frac (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc7d14debf23b585 : q11EdgeS000G018082F03AtanPositive.hi = N3.frac (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F03AtanPositive_exact : atanP q11EdgeS000G018082F03AtanMagnitude = q11EdgeS000G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082F03AtanMagnitude q11EdgeS000G018082F03AtanReduced q11EdgeS000G018082F03AtanShifted q11EdgeS000G018082F03AtanPositive
    q11EdgeS000G018082F03AtanReduced_exact q11EdgeS000G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03AtanMagnitude = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (47256596230460379429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46996630392460379428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082F03AtanShifted.lo = N3.frac (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b283f90e2460738
  have hBridge24 : q11EdgeS000G018082F03AtanShifted.hi = N3.frac (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_479ed158f2723c64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (11536162011245682597087512595598157535921592232394047023121093956461555034662043353143069412448575019082859596714180859005302403748527935348763884787509601 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F03AtanShifted.hi) = N3.frac (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (11536162009338413127564619391346054340691914083933253795336349409375694117954882432043185023468897366770279567000962997445004726161652723781060424982943391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F03AtanShifted.lo) = N3.frac (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082F03AtanPositive.lo = N3.frac (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcdf9a9dc2684703
  have hBridge46 : q11EdgeS000G018082F03AtanPositive.hi = N3.frac (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc7d14debf23b585
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F03AtanShifted.hi) = q11EdgeS000G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F03AtanShifted.lo) = q11EdgeS000G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082F03AtanValue_exact : atanI q11EdgeS000G018082F03AtanArgument = q11EdgeS000G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082F03AtanArgument q11EdgeS000G018082F03AtanMagnitude q11EdgeS000G018082F03AtanPositive q11EdgeS000G018082F03AtanValue
    q11EdgeS000G018082F03AtanMagnitude_exact q11EdgeS000G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03AtanArgument = N3.frac (47256596230460379429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (47256596230460379429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47256596230460379429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F03AtanPositive.lo = N3.frac (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcdf9a9dc2684703
  have hBridge10 : q11EdgeS000G018082F03AtanPositive.hi = N3.frac (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc7d14debf23b585
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721060303830 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8023747480219299311074307908430065951194497944991982485314051064836591966709345617040880478915083962916524276864513521757408959376598995037413662111411749133473697234944 rfl
  have hInt13 : (62609210447371217784863815795702036978502018550748442694109326537519658326137245443472815594871984343488906438418122043851313430266317432621752321814514885149342637077219 : Int) * 1099511627776 < ((1721060303830 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31974592345269445951171821077463815291101140337345759876414155227451371048440547320436577558416825965160106226207845256077386863406985946935021104941388250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G018082F03AtanPositive.lo) = N3.frac (1721060303830) 1099511627776 := root129_rdn_cert (1721060303830 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721060303832 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8023747700112497988968936513659530989082541590581117621878277578214641876255419391332230582199322789238948726893924141881233218134430034032558794002183023354471207927807 rfl
  have hInt17 : (62609210447407596063214802619727477668223239089561823103963549642930634851451195788157138336678455809296147321090461560638766469515437680100703359716819463950086158568733 : Int) * 1099511627776 ≤ (1721060303832 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31974592125376247273277192472234350253213096691756624739849928714073321138894473546145227455132587138837681776178434635953562604649154907939875973050616976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G018082F03AtanPositive.hi) = N3.frac (1721060303832) 1099511627776 := root129_rup_cert (1721060303832 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082F03AtanValue.lo = N3.frac (860530151915) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G018082F03AtanValue.hi = N3.frac (215132537979) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721060303830 : Int) * 549755813888 = (860530151915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082F03AtanPositive.lo) = q11EdgeS000G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721060303832 : Int) * 137438953472 = (215132537979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082F03AtanPositive.hi) = q11EdgeS000G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082F03 : EV := ⟨⟨((1273677694285 : Rat) / 274877906944), ((5094710777147 : Rat) / 1099511627776)⟩, ⟨((3905387220625 : Rat) / 2199023255552), ((3905387220627 : Rat) / 2199023255552)⟩, ⟨((860530151915 : Rat) / 549755813888), ((215132537979 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G018082F03AtU_exact : edge q11EdgeS000G018082F03U q11EdgeS000G018082Y = q11EdgeS000G018082F03 := by
  refine q11Edge082_exact q11EdgeS000G018082F03U q11EdgeS000G018082Y q11EdgeS000G018082F03LogArgument q11EdgeS000G018082F03AtanArgument q11EdgeS000G018082F03LogValue q11EdgeS000G018082F03AtanValue q11EdgeS000G018082F03
    q11EdgeS000G018082F03LogArgument_exact q11EdgeS000G018082F03AtanArgument_exact q11EdgeS000G018082F03LogValue_exact q11EdgeS000G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F03U = N3.frac (47256596230460379429) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (47256596230460379429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47256596230460379429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082F03LogValue.lo = N3.frac (3905387220625) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082F03LogValue.hi = N3.frac (3905387220627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905387220625 : Int) * (2199023255552 : Int) = (3905387220625 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) = N3.frac (3905387220625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905387220627 : Int) * (2199023255552 : Int) = (3905387220627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) = N3.frac (3905387220627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082F03AtanValue.lo = N3.frac (860530151915) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G018082F03AtanValue.hi = N3.frac (215132537979) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905387220625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706363965073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706363965073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47256596230460379429 : Int) * (1706363965073 : Int) * (17595728475687924425251880960000 : Int) = (80636952919662158342696483683317 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (80636952919662158342696483683317) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (860530151915 : Int) * (6873331435815595478614016 : Int) = (349544440729453562140625 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.lo) = N3.frac (349544440729453562140625) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((80636952919662158342696483683317 : Int) * 6873331435815595478614016 + (349544440729453562140625 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (81531786687929559461776483683317 : Int) * 17595728475687924425251880960000 * 6873331435815595478614016 := rfl
  have hBridge57 : ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.lo)) = N3.frac (81531786687929559461776483683317) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905387220627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706363965075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706363965075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (703829139027516977010075238400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47256596230460379429 : Int) * (1706363965075 : Int) * (703829139027516977010075238400 : Int) = (3225478116790266861406296177687 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (3225478116790266861406296177687) (703829139027516977010075238400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (215132537979 : Int) * (1718332858953898869653504 : Int) = (87386110182464939690625 : Int) * 1600322182247321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.hi) = N3.frac (87386110182464939690625) (1718332858953898869653504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (703829139027516977010075238400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (703829139027516977010075238400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3225478116790266861406296177687 : Int) * 1718332858953898869653504 + (87386110182464939690625 : Int) * 703829139027516977010075238400) * (703829139027516977010075238400 : Int) = (3261271467521004500703576177687 : Int) * 703829139027516977010075238400 * 1718332858953898869653504 := rfl
  have hBridge77 : ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.hi)) = N3.frac (3261271467521004500703576177687) (703829139027516977010075238400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5094710777140 : Int) * 17595728475687924425251880960000 ≤ (81531786687929559461776483683317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14584610355845741353009510612992 rfl
  have hInt80 : (81531786687929559461776483683317 : Int) * 1099511627776 < ((5094710777140 : Int)+1) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3011118119842183072242370347007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.lo))) = N3.frac (5094710777140) 1099511627776 := root129_rdn_cert (5094710777140 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (703829139027516977010075238400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5094710777147 : Int)-1) * 703829139027516977010075238400 < (3261271467521004500703576177687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562877417502147092254359027711 rfl
  have hInt84 : (3261271467521004500703576177687 : Int) * 1099511627776 ≤ (5094710777147 : Int) * 703829139027516977010075238400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140951721525369884755716210688 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.hi))) = N3.frac (5094710777147) 1099511627776 := root129_rup_cert (5094710777147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082F03.g.lo = N3.frac (1273677694285) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5094710777140 : Int) * 274877906944 = (1273677694285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.lo))) = q11EdgeS000G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082F03.g.hi = N3.frac (5094710777147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5094710777147 : Int) * 1099511627776 = (5094710777147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F03AtanValue.hi))) = q11EdgeS000G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082F03.l.lo = N3.frac (3905387220625) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905387220625 : Int) * 2199023255552 = (3905387220625 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.lo) = q11EdgeS000G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082F03.l.hi = N3.frac (3905387220627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905387220627 : Int) * 2199023255552 = (3905387220627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F03LogValue.hi) = q11EdgeS000G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082F03.a.lo = N3.frac (860530151915) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860530151915 : Int) * 549755813888 = (860530151915 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G018082F03AtanValue.lo = q11EdgeS000G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082F03.a.hi = N3.frac (215132537979) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215132537979 : Int) * 137438953472 = (215132537979 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G018082F03AtanValue.hi = q11EdgeS000G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082F03_exact : edge (q11EdgeS000G018082X + frequencyEdge 3) q11EdgeS000G018082Y = q11EdgeS000G018082F03 := by
  rw [q11EdgeS000G018082F03U_exact]
  exact q11EdgeS000G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
