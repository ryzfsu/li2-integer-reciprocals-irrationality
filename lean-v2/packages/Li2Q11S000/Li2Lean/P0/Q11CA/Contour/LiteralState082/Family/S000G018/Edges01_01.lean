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
def q11EdgeS000G018082P01U : Rat := ((8125176974709267527 : Rat) / 4000805455618302500)
def q11EdgeS000G018082P01LogArgument : Rat := ((66035396429577405595075707020856695729 : Rat) / 16006444293705173055062572981506250000)
def q11EdgeS000G018082P01AtanArgument : Rat := ((8125176974709267527 : Rat) / 129982919000000000)
theorem q11EdgeS000G018082P01U_exact : q11EdgeS000G018082X - pinnedEdge 1 = q11EdgeS000G018082P01U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (12 : Int) * 8001610911236605000) * (4000805455618302500 : Int) = (8125176974709267527 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 1) = N3.frac (8125176974709267527) (4000805455618302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P01U = N3.frac (8125176974709267527) (4000805455618302500) := rfl
  have hInt9 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8125176974709267527 : Int) * 4000805455618302500 = (8125176974709267527 : Int) * 4000805455618302500 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 1) = q11EdgeS000G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P01LogArgument_exact : q11EdgeS000G018082P01U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P01LogArgument := by
  have hBridge1 : q11EdgeS000G018082P01U = N3.frac (8125176974709267527) (4000805455618302500) := rfl
  have hInt2 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8125176974709267527 : Int) * (8125176974709267527 : Int) * (16006444293705173055062572981506250000 : Int) = (66018500870345645034075707020856695729 : Int) * 4000805455618302500 * 4000805455618302500 := rfl
  have hBridge6 : (q11EdgeS000G018082P01U * q11EdgeS000G018082P01U) = N3.frac (66018500870345645034075707020856695729) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01U ^ 2) = (q11EdgeS000G018082P01U * q11EdgeS000G018082P01U) := pow_two q11EdgeS000G018082P01U
  have hBridge8 : (q11EdgeS000G018082P01U ^ 2) = N3.frac (66018500870345645034075707020856695729) (16006444293705173055062572981506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((66018500870345645034075707020856695729 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 16006444293705173055062572981506250000) * (16006444293705173055062572981506250000 : Int) = (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P01U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P01LogArgument = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := rfl
  have hInt23 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 = (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P01U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P01AtanArgument_exact : q11EdgeS000G018082P01U / q11EdgeS000G018082Y = q11EdgeS000G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P01U = N3.frac (8125176974709267527) (4000805455618302500) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8125176974709267527 : Int) * 1600322182247321 * (129982919000000000 : Int) = (8125176974709267527 : Int) * 4000805455618302500 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P01U / q11EdgeS000G018082Y) = N3.frac (8125176974709267527) (129982919000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P01AtanArgument = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hInt10 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8125176974709267527 : Int) * 129982919000000000 = (8125176974709267527 : Int) * 129982919000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P01U / q11EdgeS000G018082Y) = q11EdgeS000G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P01LogK : Int := 2
def q11EdgeS000G018082P01LogDown : Rat := ((141752840463 : Rat) / 137438953472)
def q11EdgeS000G018082P01LogUp : Rat := ((1134022723705 : Rat) / 1099511627776)
def q11EdgeS000G018082P01LogY : Rat := ((4313886991 : Rat) / 279191793935)
theorem q11EdgeS000G018082P01LogK_exact : logRed q11EdgeS000G018082P01LogArgument = q11EdgeS000G018082P01LogK := by
  have hBridge1 : q11EdgeS000G018082P01LogArgument = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := rfl
  have hInt2 : (16006444293705173055062572981506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5281767017268338858842175444534344369 : Int) * 66035396429577405595075707020856695729 + (-21790197275177903688759755652995663638 : Int) * 16006444293705173055062572981506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P01LogArgument.num = (66035396429577405595075707020856695729 : Int) ∧ q11EdgeS000G018082P01LogArgument.den = (16006444293705173055062572981506250000 : Nat) := N3.canonical hInt2 (5281767017268338858842175444534344369) (-21790197275177903688759755652995663638) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 66035396429577405595075707020856695729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66035396429577405595075707020856695729 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66035396429577405595075707020856695729 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16006444293705173055062572981506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16006444293705173055062572981506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16006444293705173055062572981506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66035396429577405595075707020856695729 : Int) * 1 * (64025777174820692220250291926025000000 : Int) = (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P01LogArgument / pow2z (2 : Int)) = N3.frac (66035396429577405595075707020856695729) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66035396429577405595075707020856695729 : Int) * 3 ≤ (4 : Int) * 64025777174820692220250291926025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57996919410550552095774046641529912813 rfl
  have hBridge42 : (q11EdgeS000G018082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt45 : (2 : Int) * 64025777174820692220250291926025000000 ≤ (66035396429577405595075707020856695729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70054634939090832344726537210520087187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66035396429577405595075707020856695729 : Int) - (Nat.log2 16006444293705173055062572981506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G018082P01LogDown_exact : rdn (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK) = q11EdgeS000G018082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogArgument = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := rfl
  have hInt10 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66035396429577405595075707020856695729 : Int) * 1 * (64025777174820692220250291926025000000 : Int) = (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK) = N3.frac (66035396429577405595075707020856695729) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64025777174820692220250291926025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134022723704 : Int) * 64025777174820692220250291926025000000 ≤ (66035396429577405595075707020856695729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62556218205741441904226521024936968704 rfl
  have hInt18 : (66035396429577405595075707020856695729 : Int) * 1099511627776 < ((1134022723704 : Int)+1) * 64025777174820692220250291926025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469558969079250316023770901088031295 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK)) = N3.frac (1134022723704) 1099511627776 := root129_rdn_cert (1134022723704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P01LogDown = N3.frac (141752840463) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134022723704 : Int) * 137438953472 = (141752840463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK)) = q11EdgeS000G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P01LogUp_exact : rup (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK) = q11EdgeS000G018082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogArgument = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := rfl
  have hInt10 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66035396429577405595075707020856695729 : Int) * 1 * (64025777174820692220250291926025000000 : Int) = (66035396429577405595075707020856695729 : Int) * 16006444293705173055062572981506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK) = N3.frac (66035396429577405595075707020856695729) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64025777174820692220250291926025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134022723705 : Int)-1) * 64025777174820692220250291926025000000 < (66035396429577405595075707020856695729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62556218205741441904226521024936968703 rfl
  have hInt18 : (66035396429577405595075707020856695729 : Int) * 1099511627776 ≤ (1134022723705 : Int) * 64025777174820692220250291926025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469558969079250316023770901088031296 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK)) = N3.frac (1134022723705) 1099511627776 := root129_rup_cert (1134022723705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P01LogUp = N3.frac (1134022723705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134022723705 : Int) * 1099511627776 = (1134022723705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P01LogArgument / pow2z q11EdgeS000G018082P01LogK)) = q11EdgeS000G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P01LogY_exact : logCoordinate q11EdgeS000G018082P01LogDown = q11EdgeS000G018082P01LogY := by
  have hBridge1 : q11EdgeS000G018082P01LogDown = N3.frac (141752840463) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141752840463 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (4313886991 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P01LogDown - (1 : Rat)) = N3.frac (4313886991) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141752840463 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (279191793935 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P01LogDown + (1 : Rat)) = N3.frac (279191793935) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4313886991 : Int) * 137438953472 * (279191793935 : Int) = (4313886991 : Int) * 137438953472 * (279191793935 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P01LogDown - (1 : Rat)) / (q11EdgeS000G018082P01LogDown + (1 : Rat))) = N3.frac (4313886991) (279191793935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P01LogDown = ((q11EdgeS000G018082P01LogDown - (1 : Rat)) / (q11EdgeS000G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P01LogDown = N3.frac (4313886991) (279191793935) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt23 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4313886991 : Int) * 279191793935 = (4313886991 : Int) * 279191793935 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P01LogDown = q11EdgeS000G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P01LogH0 : Rat := ((1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588 : Rat) / 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125)
def q11EdgeS000G018082P01LogH1 : Rat := ((8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623 : Rat) / 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125)
def q11EdgeS000G018082P01LogH2 : Rat := ((65652791116286121298839673645077272991978064298132468798630368164336608 : Rat) / 328207975441974162841784429980352657426689563311108279723657617053703125)
def q11EdgeS000G018082P01LogH3 : Rat := ((601625788545842195161933604900683241718306890543 : Rat) / 4210598502420475074136141450704610591547833483125)
def q11EdgeS000G018082P01LogH4 : Rat := ((857596122395818601933204 : Rat) / 7716857722263706775638275)
def q11EdgeS000G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P01LogP1 : Rat := ((18609620971119034081 : Rat) / 77948057800643502784225)
def q11EdgeS000G018082P01LogP2 : Rat := ((346317992688713341101096794414439514561 : Rat) / 6075899714892460424438876552243305326908850625)
def q11EdgeS000G018082P01LogP3 : Rat := ((6444846579415728111555912848066237840400614199476854753441 : Rat) / 473604582167350884331579264040912925579638619496548744189982131390625)
def q11EdgeS000G018082P01LogP4 : Rat := ((119936152059939707181811887889126720077778678296324365231826946097557331022721 : Rat) / 36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625)
def q11EdgeS000G018082P01LogP5 : Rat := ((2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401 : Rat) / 2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625)
def q11EdgeS000G018082P01LogP6 : Rat := ((41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481 : Rat) / 224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625)
theorem q11EdgeS000G018082P01LogH6_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 6 0 = q11EdgeS000G018082P01LogH6 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P01LogH5_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 5 1 = q11EdgeS000G018082P01LogH5 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77948057800643502784225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH6)) = q11EdgeS000G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 5 0 q11EdgeS000G018082P01LogH6 q11EdgeS000G018082P01LogH5 q11EdgeS000G018082P01LogH6_exact hBridge32
theorem q11EdgeS000G018082P01LogH4_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 4 2 = q11EdgeS000G018082P01LogH4 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH4 = N3.frac (857596122395818601933204) (7716857722263706775638275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (857428635807078530626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (1 : Int) * (857428635807078530626475 : Int) = (18609620971119034081 : Int) * 77948057800643502784225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH5) = N3.frac (18609620971119034081) (857428635807078530626475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (857428635807078530626475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7716857722263706775638275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 857428635807078530626475 + (18609620971119034081 : Int) * 9) * (7716857722263706775638275 : Int) = (857596122395818601933204 : Int) * 9 * 857428635807078530626475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH5)) = N3.frac (857596122395818601933204) (7716857722263706775638275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7716857722263706775638275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7716857722263706775638275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (857596122395818601933204 : Int) * 7716857722263706775638275 = (857596122395818601933204 : Int) * 7716857722263706775638275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH5)) = q11EdgeS000G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 4 1 q11EdgeS000G018082P01LogH5 q11EdgeS000G018082P01LogH4 q11EdgeS000G018082P01LogH5_exact hBridge32
theorem q11EdgeS000G018082P01LogH3_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 3 3 = q11EdgeS000G018082P01LogH3 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH3 = N3.frac (601625788545842195161933604900683241718306890543) (4210598502420475074136141450704610591547833483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH4 = N3.frac (857596122395818601933204) (7716857722263706775638275) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7716857722263706775638275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601514071774353582019448778672087227363976211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (857596122395818601933204 : Int) * (601514071774353582019448778672087227363976211875 : Int) = (15959538784087591783546604085144907761525524 : Int) * 77948057800643502784225 * 7716857722263706775638275 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH4) = N3.frac (15959538784087591783546604085144907761525524) (601514071774353582019448778672087227363976211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601514071774353582019448778672087227363976211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4210598502420475074136141450704610591547833483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 601514071774353582019448778672087227363976211875 + (15959538784087591783546604085144907761525524 : Int) * 7) * (4210598502420475074136141450704610591547833483125 : Int) = (601625788545842195161933604900683241718306890543 : Int) * 7 * 601514071774353582019448778672087227363976211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH4)) = N3.frac (601625788545842195161933604900683241718306890543) (4210598502420475074136141450704610591547833483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4210598502420475074136141450704610591547833483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4210598502420475074136141450704610591547833483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601625788545842195161933604900683241718306890543 : Int) * 4210598502420475074136141450704610591547833483125 = (601625788545842195161933604900683241718306890543 : Int) * 4210598502420475074136141450704610591547833483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH4)) = q11EdgeS000G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 3 2 q11EdgeS000G018082P01LogH4 q11EdgeS000G018082P01LogH3 q11EdgeS000G018082P01LogH4_exact hBridge32
theorem q11EdgeS000G018082P01LogH2_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 2 4 = q11EdgeS000G018082P01LogH2 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH2 = N3.frac (65652791116286121298839673645077272991978064298132468798630368164336608) (328207975441974162841784429980352657426689563311108279723657617053703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH3 = N3.frac (601625788545842195161933604900683241718306890543) (4210598502420475074136141450704610591547833483125) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4210598502420475074136141450704610591547833483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (601625788545842195161933604900683241718306890543 : Int) * (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) = (11196027891288730482787649006741506640151635910812853898844753595983 : Int) * 77948057800643502784225 * 4210598502420475074136141450704610591547833483125 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH3) = N3.frac (11196027891288730482787649006741506640151635910812853898844753595983) (328207975441974162841784429980352657426689563311108279723657617053703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328207975441974162841784429980352657426689563311108279723657617053703125 + (11196027891288730482787649006741506640151635910812853898844753595983 : Int) * 5) * (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) = (65652791116286121298839673645077272991978064298132468798630368164336608 : Int) * 5 * 328207975441974162841784429980352657426689563311108279723657617053703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH3)) = N3.frac (65652791116286121298839673645077272991978064298132468798630368164336608) (328207975441974162841784429980352657426689563311108279723657617053703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65652791116286121298839673645077272991978064298132468798630368164336608 : Int) * 328207975441974162841784429980352657426689563311108279723657617053703125 = (65652791116286121298839673645077272991978064298132468798630368164336608 : Int) * 328207975441974162841784429980352657426689563311108279723657617053703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH3)) = q11EdgeS000G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 2 3 q11EdgeS000G018082P01LogH3 q11EdgeS000G018082P01LogH2 q11EdgeS000G018082P01LogH3_exact hBridge32
theorem q11EdgeS000G018082P01LogH1_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 1 5 = q11EdgeS000G018082P01LogH1 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH1 = N3.frac (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623) (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH2 = N3.frac (65652791116286121298839673645077272991978064298132468798630368164336608) (328207975441974162841784429980352657426689563311108279723657617053703125) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328207975441974162841784429980352657426689563311108279723657617053703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (65652791116286121298839673645077272991978064298132468798630368164336608 : Int) * (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) = (1221773558370135622214748631214087937305688593499098616746881983908195454472939833107937248 : Int) * 77948057800643502784225 * 328207975441974162841784429980352657426689563311108279723657617053703125 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH2) = N3.frac (1221773558370135622214748631214087937305688593499098616746881983908195454472939833107937248) (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 + (1221773558370135622214748631214087937305688593499098616746881983908195454472939833107937248 : Int) * 3) * (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) = (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623 : Int) * 3 * 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH2)) = N3.frac (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623) (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623 : Int) * 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 = (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623 : Int) * 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH2)) = q11EdgeS000G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 1 4 q11EdgeS000G018082P01LogH2 q11EdgeS000G018082P01LogH1 q11EdgeS000G018082P01LogH2_exact hBridge32
theorem q11EdgeS000G018082P01LogH0_exact : hsum (q11EdgeS000G018082P01LogY ^ 2) 0 6 = q11EdgeS000G018082P01LogH0 := by
  have hBridge1 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt2 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge6 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge8 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P01LogH0 = N3.frac (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588) (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P01LogH1 = N3.frac (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623) (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125) := rfl
  have hInt19 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18609620971119034081 : Int) * (8528946520352765248055476682620475296050241968837659074541306731778888422692910207261135671623 : Int) * (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) = (158720462026709533789001555051406529007296673361554172290720575347585209069371507564663576979648399217620961583463 : Int) * 77948057800643502784225 * 25583174240383185337299785801967783624338808840732479927773679549384940681715311802284083203125 := rfl
  have hBridge23 : ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH1) = N3.frac (158720462026709533789001555051406529007296673361554172290720575347585209069371507564663576979648399217620961583463) (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 + (158720462026709533789001555051406529007296673361554172290720575347585209069371507564663576979648399217620961583463 : Int) * 1) * (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) = (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588 : Int) * 1 * 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH1)) = N3.frac (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588) (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588 : Int) * 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 = (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588 : Int) * 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P01LogY ^ 2) * q11EdgeS000G018082P01LogH1)) = q11EdgeS000G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 0 5 q11EdgeS000G018082P01LogH1 q11EdgeS000G018082P01LogH0 q11EdgeS000G018082P01LogH1_exact hBridge32
theorem q11EdgeS000G018082P01LogP0_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P01LogP0 := by
  have hBridge1 : q11EdgeS000G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P01LogP1_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P01LogP1 := by
  have hBridge1 : q11EdgeS000G018082P01LogP1 = N3.frac (18609620971119034081) (77948057800643502784225) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18609620971119034081 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 1 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP0 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18609620971119034081 : Int) * 77948057800643502784225 = (18609620971119034081 : Int) * 77948057800643502784225 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP0 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 0 q11EdgeS000G018082P01LogP0 q11EdgeS000G018082P01LogP1 q11EdgeS000G018082P01LogP0_exact hBridge19
theorem q11EdgeS000G018082P01LogP2_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P01LogP2 := by
  have hBridge1 : q11EdgeS000G018082P01LogP2 = N3.frac (346317992688713341101096794414439514561) (6075899714892460424438876552243305326908850625) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP1 = N3.frac (18609620971119034081) (77948057800643502784225) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6075899714892460424438876552243305326908850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18609620971119034081 : Int) * (18609620971119034081 : Int) * (6075899714892460424438876552243305326908850625 : Int) = (346317992688713341101096794414439514561 : Int) * 77948057800643502784225 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP1 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (346317992688713341101096794414439514561) (6075899714892460424438876552243305326908850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6075899714892460424438876552243305326908850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6075899714892460424438876552243305326908850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346317992688713341101096794414439514561 : Int) * 6075899714892460424438876552243305326908850625 = (346317992688713341101096794414439514561 : Int) * 6075899714892460424438876552243305326908850625 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP1 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 1 q11EdgeS000G018082P01LogP1 q11EdgeS000G018082P01LogP2 q11EdgeS000G018082P01LogP1_exact hBridge19
theorem q11EdgeS000G018082P01LogP3_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P01LogP3 := by
  have hBridge1 : q11EdgeS000G018082P01LogP3 = N3.frac (6444846579415728111555912848066237840400614199476854753441) (473604582167350884331579264040912925579638619496548744189982131390625) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP2 = N3.frac (346317992688713341101096794414439514561) (6075899714892460424438876552243305326908850625) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (6075899714892460424438876552243305326908850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473604582167350884331579264040912925579638619496548744189982131390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346317992688713341101096794414439514561 : Int) * (18609620971119034081 : Int) * (473604582167350884331579264040912925579638619496548744189982131390625 : Int) = (6444846579415728111555912848066237840400614199476854753441 : Int) * 6075899714892460424438876552243305326908850625 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP2 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (6444846579415728111555912848066237840400614199476854753441) (473604582167350884331579264040912925579638619496548744189982131390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473604582167350884331579264040912925579638619496548744189982131390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473604582167350884331579264040912925579638619496548744189982131390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6444846579415728111555912848066237840400614199476854753441 : Int) * 473604582167350884331579264040912925579638619496548744189982131390625 = (6444846579415728111555912848066237840400614199476854753441 : Int) * 473604582167350884331579264040912925579638619496548744189982131390625 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP2 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 2 q11EdgeS000G018082P01LogP2 q11EdgeS000G018082P01LogP3 q11EdgeS000G018082P01LogP2_exact hBridge19
theorem q11EdgeS000G018082P01LogP4_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P01LogP4 := by
  have hBridge1 : q11EdgeS000G018082P01LogP4 = N3.frac (119936152059939707181811887889126720077778678296324365231826946097557331022721) (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP3 = N3.frac (6444846579415728111555912848066237840400614199476854753441) (473604582167350884331579264040912925579638619496548744189982131390625) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (473604582167350884331579264040912925579638619496548744189982131390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6444846579415728111555912848066237840400614199476854753441 : Int) * (18609620971119034081 : Int) * (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 : Int) = (119936152059939707181811887889126720077778678296324365231826946097557331022721 : Int) * 473604582167350884331579264040912925579638619496548744189982131390625 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP3 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (119936152059939707181811887889126720077778678296324365231826946097557331022721) (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119936152059939707181811887889126720077778678296324365231826946097557331022721 : Int) * 36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 = (119936152059939707181811887889126720077778678296324365231826946097557331022721 : Int) * 36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP3 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 3 q11EdgeS000G018082P01LogP3 q11EdgeS000G018082P01LogP4 q11EdgeS000G018082P01LogP3_exact hBridge19
theorem q11EdgeS000G018082P01LogP5_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P01LogP5 := by
  have hBridge1 : q11EdgeS000G018082P01LogP5 = N3.frac (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401) (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP4 = N3.frac (119936152059939707181811887889126720077778678296324365231826946097557331022721) (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119936152059939707181811887889126720077778678296324365231826946097557331022721 : Int) * (18609620971119034081 : Int) * (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 : Int) = (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401 : Int) * 36916557345430281872005462917702429472350373507550476086253505843268312672027866958562890625 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP4 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401) (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401 : Int) * 2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 = (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401 : Int) * 2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP4 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 4 q11EdgeS000G018082P01LogP4 q11EdgeS000G018082P01LogP5 q11EdgeS000G018082P01LogP4_exact hBridge19
theorem q11EdgeS000G018082P01LogP6_exact : (q11EdgeS000G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P01LogP6 := by
  have hBridge1 : q11EdgeS000G018082P01LogP6 = N3.frac (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481) (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625) := rfl
  have hBridge2 : q11EdgeS000G018082P01LogP5 = N3.frac (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401) (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625) := rfl
  have hBridge3 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hInt4 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge8 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge10 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge9.trans hBridge8
  have hInt11 : (2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2231966330569975313405376998598389610825634071736943092928867629233268391754976872325193384354401 : Int) * (18609620971119034081 : Int) * (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 : Int) = (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481 : Int) * 2877573945762370084665160286890087676183141921423637409395633469344944589327011082574938185037201227821951650390625 * 77948057800643502784225 := rfl
  have hBridge15 : (q11EdgeS000G018082P01LogP5 * (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481) (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481 : Int) * 224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 = (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481 : Int) * 224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 := rfl
  have hBridge19 : (q11EdgeS000G018082P01LogP5 * (q11EdgeS000G018082P01LogY ^ 2)) = q11EdgeS000G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01LogY ^ 2) 5 q11EdgeS000G018082P01LogP5 q11EdgeS000G018082P01LogP6 q11EdgeS000G018082P01LogP5_exact hBridge19
def q11EdgeS000G018082P01LogPositive : QI := ⟨((1558227327253 : Rat) / 1099511627776), ((1558227327255 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P01LogPositive_exact : logPos q11EdgeS000G018082P01LogArgument q11EdgeS000G018082P01LogK = q11EdgeS000G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P01LogArgument q11EdgeS000G018082P01LogK q11EdgeS000G018082P01LogDown q11EdgeS000G018082P01LogUp q11EdgeS000G018082P01LogY q11EdgeS000G018082P01LogH0 q11EdgeS000G018082P01LogP6 q11EdgeS000G018082P01LogPositive
    q11EdgeS000G018082P01LogDown_exact q11EdgeS000G018082P01LogUp_exact q11EdgeS000G018082P01LogY_exact q11EdgeS000G018082P01LogH0_exact q11EdgeS000G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01LogDown = N3.frac (141752840463) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G018082P01LogUp = N3.frac (1134022723705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P01LogY = N3.frac (4313886991) (279191793935) := rfl
  have hBridge7 : q11EdgeS000G018082P01LogH0 = N3.frac (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588) (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125) := rfl
  have hBridge8 : q11EdgeS000G018082P01LogP6 = N3.frac (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481) (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141752840463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141752840462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (279191793935 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279191793934 rfl
  have hInt15 : (0 : Int) * 279191793935 ≤ (4313886991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4313886991 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4313886991 : Int) * (1994317464875349178206745080369882166123924648219942278883464714831394185612688051731996825807760099279830114682286588 : Int) * (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) = (8603260167649868256448618310660884144644899433820260303646272438318676135707614350907796125305389359132127600417954210106976708 : Int) * 279191793935 * 1994158744413322468672956078814830759594917351546580724711173994256046600403618680224432162230780450880612493720703125 := rfl
  have hBridge21 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0) = N3.frac (8603260167649868256448618310660884144644899433820260303646272438318676135707614350907796125305389359132127600417954210106976708) (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8603260167649868256448618310660884144644899433820260303646272438318676135707614350907796125305389359132127600417954210106976708 : Int) * (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) = (17206520335299736512897236621321768289289798867640520607292544876637352271415228701815592250610778718264255200835908420213953416 : Int) * 1 * 556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) = N3.frac (17206520335299736512897236621321768289289798867640520607292544876637352271415228701815592250610778718264255200835908420213953416) (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (62623082398725720177455188835388073213950152604052658970235340319519493246426290219644410985992678577777081734554962521067463296929057549007568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4313886991 : Int) * (41536047432206611036283340434901524939935946041172511580574151939078569470691291934481809986285607873397276901340481 : Int) * (62623082398725720177455188835388073213950152604052658970235340319519493246426290219644410985992678577777081734554962521067463296929057549007568359375 : Int) = (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 279191793935 * 224301300249911015270382211978490016051660901062910959121257527584787225298740190995952135329341260560775162578758844497724700996337890625 := rfl
  have hBridge31 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) = N3.frac (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671) (62623082398725720177455188835388073213950152604052658970235340319519493246426290219644410985992678577777081734554962521067463296929057549007568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (279191793935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4313886991 : Int) * (4313886991 : Int) * (77948057800643502784225 : Int) = (18609620971119034081 : Int) * 279191793935 * 279191793935 := rfl
  have hBridge36 : (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) = N3.frac (18609620971119034081) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082P01LogY ^ 2) = (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogY) := pow_two q11EdgeS000G018082P01LogY
  have hBridge38 : (q11EdgeS000G018082P01LogY ^ 2) = N3.frac (18609620971119034081) (77948057800643502784225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77948057800643502784225 - (18609620971119034081 : Int) * 1) * (77948057800643502784225 : Int) = (77929448179672383750144 : Int) * 1 * 77948057800643502784225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2)) = N3.frac (77929448179672383750144) (77948057800643502784225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (62623082398725720177455188835388073213950152604052658970235340319519493246426290219644410985992678577777081734554962521067463296929057549007568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77948057800643502784225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62608131521688296154608605741472774746326691140603792404324643602800689607904683237889469988203534131763777054669948985747124857818474086400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77929448179672383750144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 77948057800643502784225 * (62608131521688296154608605741472774746326691140603792404324643602800689607904683237889469988203534131763777054669948985747124857818474086400000000000 : Int) = (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 62623082398725720177455188835388073213950152604052658970235340319519493246426290219644410985992678577777081734554962521067463296929057549007568359375 * (77929448179672383750144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))) = N3.frac (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671) (62608131521688296154608605741472774746326691140603792404324643602800689607904683237889469988203534131763777054669948985747124857818474086400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (62608131521688296154608605741472774746326691140603792404324643602800689607904683237889469988203534131763777054669948985747124857818474086400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * (31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 : Int) = (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 1 * 62608131521688296154608605741472774746326691140603792404324643602800689607904683237889469988203534131763777054669948985747124857818474086400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2)))) = N3.frac (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671) (31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G018082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G018082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G018082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134022723705 : Int) * 137438953472 - (141752840463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134022723704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141752840463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1134022723704 : Int) = (1 : Int) * 1099511627776 * (141752840463 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) / q11EdgeS000G018082P01LogDown) = N3.frac (1) (1134022723704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17206520335299736512897236621321768289289798867640520607292544876637352271415228701815592250610778718264255200835908420213953416 : Int) * 31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 - (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875) * (2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000 : Int) = (74494146379012216982439380754294037536792415956333778376893257404913442248389401901465581752438159892423039942485190662882630828264572379641102761661 : Int) * 556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 * 31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) = N3.frac (74494146379012216982439380754294037536792415956333778376893257404913442248389401901465581752438159892423039942485190662882630828264572379641102761661) (2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((74494146379012216982439380754294037536792415956333778376893257404913442248389401901465581752438159892423039942485190662882630828264572379641102761661 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000) * (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Int) = (33359728363248215292346002736530413065267750745022339258647157665115113671219083405063091662426159122820109558278135223274314714547727924182834153985550958549 : Int) * 2410413063584999401952431321046701827733577608913246007566498778707826549904330304658744594545836064072905416604793035951264307026011252326400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogK : Rat) * L2.lo)) = N3.frac (33359728363248215292346002736530413065267750745022339258647157665115113671219083405063091662426159122820109558278135223274314714547727924182834153985550958549) (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17206520335299736512897236621321768289289798867640520607292544876637352271415228701815592250610778718264255200835908420213953416 : Int) * 31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 + (179181814675355053773619731292145970804451734000292048094235682360848465366504920053144304425971372215575687799517491447582671 : Int) * 556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875) * (160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000 : Int) = (4966276425267481132164464983583602814338236892996851257093142864796632481586394279769943494406973443340748277691119350280255298945713204888268699533 : Int) * 556752757243922659142445446463775848454723689286348919247405052196265036087644394397536323789922545556486352633457028318310546875 * 31304065760844148077304302870736387373163345570301896202162321801400344803952341618944734994101767065881888527334974492873562428909237043200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) = N3.frac (4966276425267481132164464983583602814338236892996851257093142864796632481586394279769943494406973443340748277691119350280255298945713204888268699533) (160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134022723704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4966276425267481132164464983583602814338236892996851257093142864796632481586394279769943494406973443340748277691119350280255298945713204888268699533 : Int) * 1134022723704 + (1 : Int) * 160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000) * (482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000 : Int) = (14898829276227551820372590491332169971552672655486143172559665783263239601567739515459998032308057064893317563302367651770725258979093334984806098599 : Int) * 160694204238999960130162088069780121848905173927549733837766585247188436660288686977249639636389070938193694440319535730084287135067416821760000000000 * 1134022723704 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) / q11EdgeS000G018082P01LogDown)) = N3.frac (14898829276227551820372590491332169971552672655486143172559665783263239601567739515459998032308057064893317563302367651770725258979093334984806098599) (482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14898829276227551820372590491332169971552672655486143172559665783263239601567739515459998032308057064893317563302367651770725258979093334984806098599 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000) * (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Int) = (33359728363268972539653076934084483486409116076694119933855870816767743044017738612419049294349116017755275935847650064330142901069607615268629626108461334571 : Int) * 482082612716999880390486264209340365546715521782649201513299755741565309980866060931748918909167212814581083320958607190252861405202250465280000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) / q11EdgeS000G018082P01LogDown)) + ((q11EdgeS000G018082P01LogK : Rat) * L2.hi)) = N3.frac (33359728363268972539653076934084483486409116076694119933855870816767743044017738612419049294349116017755275935847650064330142901069607615268629626108461334571) (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558227327253 : Int) * 23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 ≤ (33359728363248215292346002736530413065267750745022339258647157665115113671219083405063091662426159122820109558278135223274314714547727924182834153985550958549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18276952924205361949835441397566920268473222457484405965562347181123162569468480241880783279469789822943929862045067057434409923238565877700972418408093057024 rfl
  have hInt114 : (33359728363248215292346002736530413065267750745022339258647157665115113671219083405063091662426159122820109558278135223274314714547727924182834153985550958549 : Int) * 1099511627776 < ((1558227327253 : Int)+1) * 23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5262237149866897834856270722029777267987496379559012077079242454695456081940995389552269401641890490268037096986114934277155575062325258299027581591906942975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogK : Rat) * L2.lo))) = N3.frac (1558227327253) 1099511627776 := root129_rdn_cert (1558227327253 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558227327255 : Int)-1) * 23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 < (33359728363268972539653076934084483486409116076694119933855870816767743044017738612419049294349116017755275935847650064330142901069607615268629626108461334571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17560597624883245637828695801646662365546201183633553834762423741583867661786789537348327171605503296574640386897448920176927409916691167372590300917552644095 rfl
  have hInt118 : (33359728363268972539653076934084483486409116076694119933855870816767743044017738612419049294349116017755275935847650064330142901069607615268629626108461334571 : Int) * 1099511627776 ≤ (1558227327255 : Int) * 23539190074072259784691712119596697536460718837043418042641589635818618651409475631433052681111680313211966959031181991711565498300891136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5978592449189014146863016317950035170914517653409864207879165894234750989622686094084725509506177016637326572133733071534638088384199968627409699082447355904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) / q11EdgeS000G018082P01LogDown)) + ((q11EdgeS000G018082P01LogK : Rat) * L2.hi))) = N3.frac (1558227327255) 1099511627776 := root129_rup_cert (1558227327255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082P01LogPositive.lo = N3.frac (1558227327253) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G018082P01LogPositive.hi = N3.frac (1558227327255) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558227327253 : Int) * 1099511627776 = (1558227327253 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogK : Rat) * L2.lo))) = q11EdgeS000G018082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558227327255 : Int) * 1099511627776 = (1558227327255 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P01LogY * q11EdgeS000G018082P01LogP6) / ((1 : Rat) - (q11EdgeS000G018082P01LogY ^ 2))))) + ((q11EdgeS000G018082P01LogUp - q11EdgeS000G018082P01LogDown) / q11EdgeS000G018082P01LogDown)) + ((q11EdgeS000G018082P01LogK : Rat) * L2.hi))) = q11EdgeS000G018082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082P01LogValue : QI := ⟨((1558227327253 : Rat) / 1099511627776), ((1558227327255 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P01LogValue_exact : logI q11EdgeS000G018082P01LogArgument = q11EdgeS000G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P01LogArgument q11EdgeS000G018082P01LogK q11EdgeS000G018082P01LogPositive q11EdgeS000G018082P01LogValue q11EdgeS000G018082P01LogK_exact q11EdgeS000G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01LogArgument = N3.frac (66035396429577405595075707020856695729) (16006444293705173055062572981506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16006444293705173055062572981506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16006444293705173055062572981506249999 rfl
  have hInt7 : (0 : Int) * 16006444293705173055062572981506250000 < (66035396429577405595075707020856695729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66035396429577405595075707020856695728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P01LogPositive.lo = N3.frac (1558227327253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082P01LogPositive.hi = N3.frac (1558227327255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P01LogValue.lo = N3.frac (1558227327253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082P01LogValue.hi = N3.frac (1558227327255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558227327253 : Int) * 1099511627776 = (1558227327253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082P01LogPositive.lo = q11EdgeS000G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558227327255 : Int) * 1099511627776 = (1558227327255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P01LogPositive.hi = q11EdgeS000G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P01AtanMagnitude : Rat := ((8125176974709267527 : Rat) / 129982919000000000)
def q11EdgeS000G018082P01AtanReduced : Rat := ((129982919000000000 : Rat) / 8125176974709267527)
def q11EdgeS000G018082P01AtanRatio : Rat := ((129982919000000000 : Rat) / 8125176974709267527)
def q11EdgeS000G018082P01AtanDown : Rat := ((1099343215 : Rat) / 68719476736)
def q11EdgeS000G018082P01AtanUp : Rat := ((17589491441 : Rat) / 1099511627776)
def q11EdgeS000G018082P01AtanIndex : Nat := 0
theorem q11EdgeS000G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P01AtanArgument = q11EdgeS000G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P01AtanArgument = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt5 : (0 : Int) * 129982919000000000 ≤ (8125176974709267527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8125176974709267527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P01AtanMagnitude = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hInt8 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8125176974709267527 : Int) * 129982919000000000 = (8125176974709267527 : Int) * 129982919000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P01AtanArgument = q11EdgeS000G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P01AtanMagnitude = q11EdgeS000G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P01AtanMagnitude = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt5 : (1 : Int) * 129982919000000000 < (8125176974709267527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7995194055709267526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 129982919000000000 * (8125176974709267527 : Int) = (129982919000000000 : Int) * 1 * (8125176974709267527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P01AtanMagnitude) = N3.frac (129982919000000000) (8125176974709267527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P01AtanReduced = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hInt14 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129982919000000000 : Int) * 8125176974709267527 = (129982919000000000 : Int) * 8125176974709267527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P01AtanMagnitude) = q11EdgeS000G018082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P01AtanIndex_exact : atIdx q11EdgeS000G018082P01AtanReduced = q11EdgeS000G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P01AtanReduced = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8125176974709267527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8125176974709267526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (129982919000000000 : Int) * 8 < (1 : Int) * 8125176974709267527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7085313622709267526 rfl
  have hBridge13 : q11EdgeS000G018082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P01AtanIndex]
theorem q11EdgeS000G018082P01AtanRatio_exact : (q11EdgeS000G018082P01AtanReduced - (q11EdgeS000G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P01AtanReduced * ((q11EdgeS000G018082P01AtanIndex : Rat) / 4)) = q11EdgeS000G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P01AtanReduced = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129982919000000000 : Int) * 1 - (0 : Int) * 8125176974709267527) * (8125176974709267527 : Int) = (129982919000000000 : Int) * 8125176974709267527 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P01AtanReduced - ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (129982919000000000) (8125176974709267527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129982919000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8125176974709267527 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P01AtanReduced * ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P01AtanReduced * ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129982919000000000 : Int) * 1 * (8125176974709267527 : Int) = (129982919000000000 : Int) * 8125176974709267527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P01AtanReduced - ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P01AtanReduced * ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129982919000000000) (8125176974709267527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P01AtanRatio = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hInt35 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8125176974709267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129982919000000000 : Int) * 8125176974709267527 = (129982919000000000 : Int) * 8125176974709267527 := rfl
  have hBridge38 : ((q11EdgeS000G018082P01AtanReduced - ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P01AtanReduced * ((q11EdgeS000G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P01AtanDown_exact : rdn q11EdgeS000G018082P01AtanRatio = q11EdgeS000G018082P01AtanDown := by
  have hBridge1 : q11EdgeS000G018082P01AtanRatio = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hInt2 : 0 < (8125176974709267527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17589491440 : Int) * 8125176974709267527 ≤ (129982919000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7632200489163531120 rfl
  have hInt4 : (129982919000000000 : Int) * 1099511627776 < ((17589491440 : Int)+1) * 8125176974709267527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492976485545736406 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P01AtanRatio) = N3.frac (17589491440) 1099511627776 := root129_rdn_cert (17589491440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17589491440 : Int) * 68719476736 = (1099343215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P01AtanRatio) = q11EdgeS000G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P01AtanUp_exact : rup q11EdgeS000G018082P01AtanRatio = q11EdgeS000G018082P01AtanUp := by
  have hBridge1 : q11EdgeS000G018082P01AtanRatio = N3.frac (129982919000000000) (8125176974709267527) := rfl
  have hInt2 : 0 < (8125176974709267527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17589491441 : Int)-1) * 8125176974709267527 < (129982919000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7632200489163531119 rfl
  have hInt4 : (129982919000000000 : Int) * 1099511627776 ≤ (17589491441 : Int) * 8125176974709267527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492976485545736407 rfl
  have hBridge5 : (rup q11EdgeS000G018082P01AtanRatio) = N3.frac (17589491441) 1099511627776 := root129_rup_cert (17589491441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P01AtanUp = N3.frac (17589491441) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17589491441 : Int) * 1099511627776 = (17589491441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P01AtanRatio) = q11EdgeS000G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P01AtanH0 : Rat := ((1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G018082P01AtanH1 : Rat := ((114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G018082P01AtanH2 : Rat := ((72968079695560026315026622700336566913940012917352762453600638033573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G018082P01AtanH3 : Rat := ((2207334409038234212958924756446044244378255359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G018082P01AtanH4 : Rat := ((51935154312026798524631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P01AtanP1 : Rat := ((1208555504366536225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G018082P01AtanP2 : Rat := ((1460606407134652760412613604237250625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G018082P01AtanP3 : Rat := ((1765223913055614621407406171913675797551955848466390625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G018082P01AtanP4 : Rat := ((2133371076562799018175930153815317943297945719337604486921292859062890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G018082P01AtanP5 : Rat := ((2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G018082P01AtanP6 : Rat := ((3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G018082P01AtanH6_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 6 0 = q11EdgeS000G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P01AtanH5_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 5 1 = q11EdgeS000G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1208555504366536225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH6)) = q11EdgeS000G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 5 0 q11EdgeS000G018082P01AtanH6 q11EdgeS000G018082P01AtanH5 q11EdgeS000G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c67c1aaf121c5e67 : q11EdgeS000G018082P01AtanH4 = N3.frac (51935154312026798524631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanH4_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 4 2 = q11EdgeS000G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH4 = N3.frac (51935154312026798524631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c67c1aaf121c5e67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1208555504366536225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-1208555504366536225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH5) = N3.frac (-1208555504366536225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-1208555504366536225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51935154312026798524631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH5)) = N3.frac (51935154312026798524631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51935154312026798524631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51935154312026798524631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH5)) = q11EdgeS000G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 4 1 q11EdgeS000G018082P01AtanH5 q11EdgeS000G018082P01AtanH4 q11EdgeS000G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a43524f9ce90c745 : q11EdgeS000G018082P01AtanH3 = N3.frac (2207334409038234212958924756446044244378255359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanH3_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 3 3 = q11EdgeS000G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH3 = N3.frac (2207334409038234212958924756446044244378255359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a43524f9ce90c745
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH4 = N3.frac (51935154312026798524631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c67c1aaf121c5e67
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1208555504366536225 : Int) * (51935154312026798524631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-62766516613925436158764649449077816257975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH4) = N3.frac (-62766516613925436158764649449077816257975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-62766516613925436158764649449077816257975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207334409038234212958924756446044244378255359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH4)) = N3.frac (2207334409038234212958924756446044244378255359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207334409038234212958924756446044244378255359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207334409038234212958924756446044244378255359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH4)) = q11EdgeS000G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 3 2 q11EdgeS000G018082P01AtanH4 q11EdgeS000G018082P01AtanH3 q11EdgeS000G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ebc0512be247fd74 : q11EdgeS000G018082P01AtanH2 = N3.frac (72968079695560026315026622700336566913940012917352762453600638033573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanH2_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 2 4 = q11EdgeS000G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH2 = N3.frac (72968079695560026315026622700336566913940012917352762453600638033573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ebc0512be247fd74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH3 = N3.frac (2207334409038234212958924756446044244378255359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a43524f9ce90c745
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1208555504366536225 : Int) * (2207334409038234212958924756446044244378255359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-2667686150020813326114096889408536610857639045554329127373879775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH3) = N3.frac (-2667686150020813326114096889408536610857639045554329127373879775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-2667686150020813326114096889408536610857639045554329127373879775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72968079695560026315026622700336566913940012917352762453600638033573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH3)) = N3.frac (72968079695560026315026622700336566913940012917352762453600638033573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72968079695560026315026622700336566913940012917352762453600638033573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72968079695560026315026622700336566913940012917352762453600638033573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH3)) = q11EdgeS000G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 2 3 q11EdgeS000G018082P01AtanH3 q11EdgeS000G018082P01AtanH2 q11EdgeS000G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2603acd7acbd0e9a : q11EdgeS000G018082P01AtanH1 = N3.frac (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanH1_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 1 5 = q11EdgeS000G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH1 = N3.frac (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2603acd7acbd0e9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH2 = N3.frac (72968079695560026315026622700336566913940012917352762453600638033573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ebc0512be247fd74
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1208555504366536225 : Int) * (72968079695560026315026622700336566913940012917352762453600638033573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-17637194871825031728503996815486723931077433680638650076816262851290180291641854136385 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH2) = N3.frac (-17637194871825031728503996815486723931077433680638650076816262851290180291641854136385) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-17637194871825031728503996815486723931077433680638650076816262851290180291641854136385 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH2)) = N3.frac (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH2)) = q11EdgeS000G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 1 4 q11EdgeS000G018082P01AtanH2 q11EdgeS000G018082P01AtanH1 q11EdgeS000G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8fe5aabf3983566a : q11EdgeS000G018082P01AtanH0 = N3.frac (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanH0_exact : hsum (-q11EdgeS000G018082P01AtanDown ^ 2) 0 6 = q11EdgeS000G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge8 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (-1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P01AtanH0 = N3.frac (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8fe5aabf3983566a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P01AtanH1 = N3.frac (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2603acd7acbd0e9a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1208555504366536225 : Int) * (114864030415788889306164795325100127339274293400506684078670362399468553629603567893999551 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-138819556212726898769900644404407741553340671076850123174630368549015804817259714969935785956976499575234975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH1) = N3.frac (-138819556212726898769900644404407741553340671076850123174630368549015804817259714969935785956976499575234975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-138819556212726898769900644404407741553340671076850123174630368549015804817259714969935785956976499575234975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH1)) = N3.frac (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P01AtanDown ^ 2)) * q11EdgeS000G018082P01AtanH1)) = q11EdgeS000G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P01AtanDown ^ 2) 0 5 q11EdgeS000G018082P01AtanH1 q11EdgeS000G018082P01AtanH0 q11EdgeS000G018082P01AtanH1_exact hBridge33
theorem q11EdgeS000G018082P01AtanP0_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ebfb5ae2f0725a70 : q11EdgeS000G018082P01AtanP1 = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP1_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP1 = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ebfb5ae2f0725a70
  have hBridge2 : q11EdgeS000G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP0 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1208555504366536225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1208555504366536225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP0 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 0 q11EdgeS000G018082P01AtanP0 q11EdgeS000G018082P01AtanP1 q11EdgeS000G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87b9e736904e8d78 : q11EdgeS000G018082P01AtanP2 = N3.frac (1460606407134652760412613604237250625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP2_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP2 = N3.frac (1460606407134652760412613604237250625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87b9e736904e8d78
  have hBridge2 : q11EdgeS000G018082P01AtanP1 = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ebfb5ae2f0725a70
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1208555504366536225 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1460606407134652760412613604237250625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP1 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (1460606407134652760412613604237250625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460606407134652760412613604237250625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1460606407134652760412613604237250625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP1 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 1 q11EdgeS000G018082P01AtanP1 q11EdgeS000G018082P01AtanP2 q11EdgeS000G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58053a5210cfb2bd : q11EdgeS000G018082P01AtanP3 = N3.frac (1765223913055614621407406171913675797551955848466390625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP3_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP3 = N3.frac (1765223913055614621407406171913675797551955848466390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_58053a5210cfb2bd
  have hBridge2 : q11EdgeS000G018082P01AtanP2 = N3.frac (1460606407134652760412613604237250625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87b9e736904e8d78
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460606407134652760412613604237250625 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1765223913055614621407406171913675797551955848466390625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP2 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (1765223913055614621407406171913675797551955848466390625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1765223913055614621407406171913675797551955848466390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1765223913055614621407406171913675797551955848466390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP2 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 2 q11EdgeS000G018082P01AtanP2 q11EdgeS000G018082P01AtanP3 q11EdgeS000G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7504b88f8338fc5 : q11EdgeS000G018082P01AtanP4 = N3.frac (2133371076562799018175930153815317943297945719337604486921292859062890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP4_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP4 = N3.frac (2133371076562799018175930153815317943297945719337604486921292859062890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f7504b88f8338fc5
  have hBridge2 : q11EdgeS000G018082P01AtanP3 = N3.frac (1765223913055614621407406171913675797551955848466390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_58053a5210cfb2bd
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1765223913055614621407406171913675797551955848466390625 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2133371076562799018175930153815317943297945719337604486921292859062890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP3 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (2133371076562799018175930153815317943297945719337604486921292859062890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2133371076562799018175930153815317943297945719337604486921292859062890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2133371076562799018175930153815317943297945719337604486921292859062890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP3 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 3 q11EdgeS000G018082P01AtanP3 q11EdgeS000G018082P01AtanP4 q11EdgeS000G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b61aa69692033293 : q11EdgeS000G018082P01AtanP5 = N3.frac (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP5_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP5 = N3.frac (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b61aa69692033293
  have hBridge2 : q11EdgeS000G018082P01AtanP4 = N3.frac (2133371076562799018175930153815317943297945719337604486921292859062890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f7504b88f8338fc5
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2133371076562799018175930153815317943297945719337604486921292859062890625 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP4 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP4 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 4 q11EdgeS000G018082P01AtanP4 q11EdgeS000G018082P01AtanP5 q11EdgeS000G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9903f4e8ac359c44 : q11EdgeS000G018082P01AtanP6 = N3.frac (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanP6_exact : (q11EdgeS000G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P01AtanP6 = N3.frac (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9903f4e8ac359c44
  have hBridge2 : q11EdgeS000G018082P01AtanP5 = N3.frac (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b61aa69692033293
  have hBridge3 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1099343215 : Int) * (1099343215 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1208555504366536225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P01AtanDown ^ 2) = (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanDown) := pow_two q11EdgeS000G018082P01AtanDown
  have hBridge10 : (q11EdgeS000G018082P01AtanDown ^ 2) = N3.frac (1208555504366536225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2578297357436333935989830755268980924325828197109894211064739548795545303674118967275390625 : Int) * (1208555504366536225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P01AtanP5 * (q11EdgeS000G018082P01AtanDown ^ 2)) = N3.frac (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P01AtanP5 * (q11EdgeS000G018082P01AtanDown ^ 2)) = q11EdgeS000G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P01AtanDown ^ 2) 5 q11EdgeS000G018082P01AtanP5 q11EdgeS000G018082P01AtanP6 q11EdgeS000G018082P01AtanP5_exact hBridge19
def q11EdgeS000G018082P01AtanSeries : QI := ⟨((109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Rat) / (9009 * 2 ^ 468)), ((109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G018082P01AtanShifted : QI := ⟨((109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Rat) / (9009 * 2 ^ 468)), ((109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G018082P01AtanPositive : QI := ⟨((1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Rat) / (859165191650390625 * 2 ^ 468)), ((1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G018082P01AtanValue : QI := ⟨((1709520835017 : Rat) / 1099511627776), ((1709520835019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18f77c6645e1de1f : q11EdgeS000G018082P01AtanSeries.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5892c4431b4e9fe0 : q11EdgeS000G018082P01AtanSeries.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanSeries_exact : atser q11EdgeS000G018082P01AtanRatio = q11EdgeS000G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P01AtanRatio q11EdgeS000G018082P01AtanDown q11EdgeS000G018082P01AtanUp q11EdgeS000G018082P01AtanH0 q11EdgeS000G018082P01AtanP6 q11EdgeS000G018082P01AtanSeries
    q11EdgeS000G018082P01AtanDown_exact q11EdgeS000G018082P01AtanUp_exact q11EdgeS000G018082P01AtanH0_exact q11EdgeS000G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01AtanDown = N3.frac (1099343215) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G018082P01AtanUp = N3.frac (17589491441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P01AtanH0 = N3.frac (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8fe5aabf3983566a
  have hBridge7 : q11EdgeS000G018082P01AtanP6 = N3.frac (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9903f4e8ac359c44
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1099343215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099343215 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1099343215 : Int) * (1627401190306053700028640152930606152229794665722388820276978012903271838599606391605373470094687734701555703393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (1789072456645883908552130857800824239291081886605101223163350199189394347065052388282000281889600368687875312469647028495 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) = N3.frac (1789072456645883908552130857800824239291081886605101223163350199189394347065052388282000281889600368687875312469647028495) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1099343215 : Int) * (3116015463223376088244683166045908099990178284574959279007245216296355712260430372676659420059770215087890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) = N3.frac (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat)) = N3.frac (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1789072456645883908552130857800824239291081886605101223163350199189394347065052388282000281889600368687875312469647028495 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) - ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat))) = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1789072456645883908552130857800824239291081886605101223163350199189394347065052388282000281889600368687875312469647028495 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (3425570457329700532005033698417287448237744063787820642277906964376606081499996443182006922308543280415963187255859375 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (109832525460967121954535627075232829840534859139411299513199584857237292305850203893579517394516643687503944938021251099136554549078702102024635 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) + ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat))) = N3.frac (109832525460967121954535627075232829840534859139411299513199584857237292305850203893579517394516643687503944938021251099136554549078702102024635) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17589491441 : Int) * 68719476736 - (1099343215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G018082P01AtanUp - q11EdgeS000G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((109832525460967121954535627075232829840534859139411299513199584857237292305850203893579517394516643687503944938021251099136554549078702102024635 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) + ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P01AtanUp - q11EdgeS000G018082P01AtanDown)) = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P01AtanSeries.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_18f77c6645e1de1f
  have hBridge52 : q11EdgeS000G018082P01AtanSeries.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5892c4431b4e9fe0
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) - ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat))) = q11EdgeS000G018082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanH0) + ((q11EdgeS000G018082P01AtanDown * q11EdgeS000G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P01AtanUp - q11EdgeS000G018082P01AtanDown)) = q11EdgeS000G018082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b2e4bedc4eec482 : q11EdgeS000G018082P01AtanShifted.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3fd6e5f266c42f2 : q11EdgeS000G018082P01AtanShifted.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanShifted_exact : atanS q11EdgeS000G018082P01AtanReduced = q11EdgeS000G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P01AtanReduced q11EdgeS000G018082P01AtanRatio q11EdgeS000G018082P01AtanIndex q11EdgeS000G018082P01AtanSeries q11EdgeS000G018082P01AtanShifted
    q11EdgeS000G018082P01AtanIndex_exact q11EdgeS000G018082P01AtanRatio_exact q11EdgeS000G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01AtanSeries.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_18f77c6645e1de1f
  have hBridge5 : q11EdgeS000G018082P01AtanSeries.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5892c4431b4e9fe0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P01AtanSeries.lo) = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P01AtanSeries.hi) = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P01AtanShifted.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b2e4bedc4eec482
  have hBridge17 : q11EdgeS000G018082P01AtanShifted.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3fd6e5f266c42f2
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P01AtanSeries.lo) = q11EdgeS000G018082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P01AtanSeries.hi) = q11EdgeS000G018082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd43e0ecbe262dba : q11EdgeS000G018082P01AtanPositive.lo = N3.frac (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e22a8429fb4946f : q11EdgeS000G018082P01AtanPositive.hi = N3.frac (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P01AtanPositive_exact : atanP q11EdgeS000G018082P01AtanMagnitude = q11EdgeS000G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P01AtanMagnitude q11EdgeS000G018082P01AtanReduced q11EdgeS000G018082P01AtanShifted q11EdgeS000G018082P01AtanPositive
    q11EdgeS000G018082P01AtanReduced_exact q11EdgeS000G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01AtanMagnitude = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt7 : (1 : Int) * 129982919000000000 < (8125176974709267527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7995194055709267526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P01AtanShifted.lo = N3.frac (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b2e4bedc4eec482
  have hBridge24 : q11EdgeS000G018082P01AtanShifted.hi = N3.frac (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3fd6e5f266c42f2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (109832525467211867273119232342718313186771119410476014916214767738665004941289484734084737704008426043651993302791100454024375743730509148983739 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P01AtanShifted.hi) = N3.frac (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (109832525460967121954530879234578970875597500162705293152796327343964882386440006714526891418487684692433694676426931458149898024101165480930885 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P01AtanShifted.lo) = N3.frac (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P01AtanPositive.lo = N3.frac (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd43e0ecbe262dba
  have hBridge46 : q11EdgeS000G018082P01AtanPositive.hi = N3.frac (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2e22a8429fb4946f
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P01AtanShifted.hi) = q11EdgeS000G018082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P01AtanShifted.lo) = q11EdgeS000G018082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P01AtanValue_exact : atanI q11EdgeS000G018082P01AtanArgument = q11EdgeS000G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P01AtanArgument q11EdgeS000G018082P01AtanMagnitude q11EdgeS000G018082P01AtanPositive q11EdgeS000G018082P01AtanValue
    q11EdgeS000G018082P01AtanMagnitude_exact q11EdgeS000G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01AtanArgument = N3.frac (8125176974709267527) (129982919000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt7 : (0 : Int) * 129982919000000000 ≤ (8125176974709267527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8125176974709267527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P01AtanPositive.lo = N3.frac (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd43e0ecbe262dba
  have hBridge10 : q11EdgeS000G018082P01AtanPositive.hi = N3.frac (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2e22a8429fb4946f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709520835017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 403028313056472802615819082929465802848020125766599074143083015067971469598537643348573026657244459846453595540061442431167026108283530540107819506099596296192 rfl
  have hInt13 : (1018097136640299810610539254016830763460297285098089488817718929376430919418947386572496564893082657499322111690598533214626119869657427429874143450048821086517 : Int) * 1099511627776 < ((1709520835017 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251780693661439445080066735596837482151175376076605766364511505373866465062822545775992490930785136367237360175023757269154296498935413050292180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P01AtanPositive.lo) = N3.frac (1709520835017) 1099511627776 := root129_rdn_cert (1709520835017 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709520835019 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 403028316656821234085952238333433024214317170109827134577192877989056727626682948256117561751693957036478020253680622941163860113415154590630464283618725330943 rfl
  have hInt17 : (1018097136640895355936096886802585102674924711021448651284911031953806058702781276496822400978811709321487822066850083420795518949802729495351615808629349398219 : Int) * 1099511627776 ≤ (1709520835019 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251780690061091013609933580192870260784878331733377705930401642452781207034677240868447955836335639177212935461404576759157462493803788999769535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G018082P01AtanPositive.hi) = N3.frac (1709520835019) 1099511627776 := root129_rup_cert (1709520835019 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P01AtanValue.lo = N3.frac (1709520835017) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082P01AtanValue.hi = N3.frac (1709520835019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709520835017 : Int) * 1099511627776 = (1709520835017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P01AtanPositive.lo) = q11EdgeS000G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709520835019 : Int) * 1099511627776 = (1709520835019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P01AtanPositive.hi) = q11EdgeS000G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P01 : EV := ⟨⟨((-148787642841 : Rat) / 274877906944), ((-595150571361 : Rat) / 1099511627776)⟩, ⟨((1558227327253 : Rat) / 2199023255552), ((1558227327255 : Rat) / 2199023255552)⟩, ⟨((1709520835017 : Rat) / 1099511627776), ((1709520835019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082P01AtU_exact : edge q11EdgeS000G018082P01U q11EdgeS000G018082Y = q11EdgeS000G018082P01 := by
  refine q11Edge082_exact q11EdgeS000G018082P01U q11EdgeS000G018082Y q11EdgeS000G018082P01LogArgument q11EdgeS000G018082P01AtanArgument q11EdgeS000G018082P01LogValue q11EdgeS000G018082P01AtanValue q11EdgeS000G018082P01
    q11EdgeS000G018082P01LogArgument_exact q11EdgeS000G018082P01AtanArgument_exact q11EdgeS000G018082P01LogValue_exact q11EdgeS000G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P01U = N3.frac (8125176974709267527) (4000805455618302500) := rfl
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
  have hInt17 : 0 < (4000805455618302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4000805455618302499 rfl
  have hInt18 : (0 : Int) * 4000805455618302500 ≤ (8125176974709267527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8125176974709267527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P01LogValue.lo = N3.frac (1558227327253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082P01LogValue.hi = N3.frac (1558227327255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558227327253 : Int) * (2199023255552 : Int) = (1558227327253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) = N3.frac (1558227327253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558227327255 : Int) * (2199023255552 : Int) = (1558227327255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) = N3.frac (1558227327255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P01AtanValue.lo = N3.frac (1709520835017) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082P01AtanValue.hi = N3.frac (1709520835019) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558227327253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640795928299 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640795928299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8125176974709267527 : Int) * (-640795928299 : Int) * (8797864237843962212625940480000 : Int) = (-5206580322102485530602301046573 : Int) * 4000805455618302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-5206580322102485530602301046573) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1709520835017 : Int) * (13746662871631190957228032 : Int) = (694401588208834608196875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.lo) = N3.frac (694401588208834608196875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (48606984739469404489646080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5206580322102485530602301046573 : Int) * 13746662871631190957228032 + (694401588208834608196875 : Int) * 8797864237843962212625940480000) * (48606984739469404489646080000 : Int) = (-26310294506347134703625972633 : Int) * 8797864237843962212625940480000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.lo)) = N3.frac (-26310294506347134703625972633) (48606984739469404489646080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558227327255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640795928297 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640795928297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8125176974709267527 : Int) * (-640795928297 : Int) * (8797864237843962212625940480000 : Int) = (-5206580322086235176652882511519 : Int) * 4000805455618302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-5206580322086235176652882511519) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1709520835019 : Int) * (13746662871631190957228032 : Int) = (694401588209647001440625 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.hi) = N3.frac (694401588209647001440625) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5206580322086235176652882511519 : Int) * 13746662871631190957228032 + (694401588209647001440625 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-4762163305632061095730882511519 : Int) * 8797864237843962212625940480000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.hi)) = N3.frac (-4762163305632061095730882511519) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (48606984739469404489646080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-595150571364 : Int) * 48606984739469404489646080000 ≤ (-26310294506347134703625972633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36756322512358834961794465792 rfl
  have hInt80 : (-26310294506347134703625972633 : Int) * 1099511627776 < ((-595150571364 : Int)+1) * 48606984739469404489646080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11850662227110569527851614207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.lo))) = N3.frac (-595150571364) 1099511627776 := root129_rdn_cert (-595150571364 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-595150571361 : Int)-1) * 8797864237843962212625940480000 < (-4762163305632061095730882511519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7496289945321412381337773408255 rfl
  have hInt84 : (-4762163305632061095730882511519 : Int) * 1099511627776 ≤ (-595150571361 : Int) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1301574292522549831288167071744 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.hi))) = N3.frac (-595150571361) 1099511627776 := root129_rup_cert (-595150571361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P01.g.lo = N3.frac (-148787642841) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-595150571364 : Int) * 274877906944 = (-148787642841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.lo))) = q11EdgeS000G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P01.g.hi = N3.frac (-595150571361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-595150571361 : Int) * 1099511627776 = (-595150571361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P01AtanValue.hi))) = q11EdgeS000G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P01.l.lo = N3.frac (1558227327253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558227327253 : Int) * 2199023255552 = (1558227327253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.lo) = q11EdgeS000G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P01.l.hi = N3.frac (1558227327255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558227327255 : Int) * 2199023255552 = (1558227327255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P01LogValue.hi) = q11EdgeS000G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P01.a.lo = N3.frac (1709520835017) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709520835017 : Int) * 1099511627776 = (1709520835017 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082P01AtanValue.lo = q11EdgeS000G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P01.a.hi = N3.frac (1709520835019) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709520835019 : Int) * 1099511627776 = (1709520835019 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082P01AtanValue.hi = q11EdgeS000G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P01_exact : edge (q11EdgeS000G018082X - pinnedEdge 1) q11EdgeS000G018082Y = q11EdgeS000G018082P01 := by
  rw [q11EdgeS000G018082P01U_exact]
  exact q11EdgeS000G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
