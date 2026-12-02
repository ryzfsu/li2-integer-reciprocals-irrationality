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
def q11EdgeS000G018082E2U : Rat := ((3247736218659051929 : Rat) / 8001610911236605000)
def q11EdgeS000G018082E2LogArgument : Rat := ((10615372782916839407146478489118621041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082E2AtanArgument : Rat := ((3247736218659051929 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082E2U_exact : q11EdgeS000G018082X - 2 = q11EdgeS000G018082E2U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 1 - (2 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (3247736218659051929 : Int) * 8001610911236605000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082X - (2 : Rat)) = N3.frac (3247736218659051929) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082E2U = N3.frac (3247736218659051929) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3247736218659051929 : Int) * 8001610911236605000 = (3247736218659051929 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - (2 : Rat)) = q11EdgeS000G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082E2LogArgument_exact : q11EdgeS000G018082E2U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082E2LogArgument := by
  have hBridge1 : q11EdgeS000G018082E2U = N3.frac (3247736218659051929) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3247736218659051929 : Int) * (3247736218659051929 : Int) * (64025777174820692220250291926025000000 : Int) = (10547790545989797163146478489118621041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082E2U * q11EdgeS000G018082E2U) = N3.frac (10547790545989797163146478489118621041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2U ^ 2) = (q11EdgeS000G018082E2U * q11EdgeS000G018082E2U) := pow_two q11EdgeS000G018082E2U
  have hBridge8 : (q11EdgeS000G018082E2U ^ 2) = N3.frac (10547790545989797163146478489118621041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10547790545989797163146478489118621041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082E2U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082E2LogArgument = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 = (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082E2U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082E2AtanArgument_exact : q11EdgeS000G018082E2U / q11EdgeS000G018082Y = q11EdgeS000G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G018082E2U = N3.frac (3247736218659051929) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3247736218659051929 : Int) * 1600322182247321 * (259965838000000000 : Int) = (3247736218659051929 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082E2U / q11EdgeS000G018082Y) = N3.frac (3247736218659051929) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082E2AtanArgument = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3247736218659051929 : Int) * 259965838000000000 = (3247736218659051929 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082E2U / q11EdgeS000G018082Y) = q11EdgeS000G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082E2LogK : Int := -3
def q11EdgeS000G018082E2LogDown : Rat := ((1458378337353 : Rat) / 1099511627776)
def q11EdgeS000G018082E2LogUp : Rat := ((729189168677 : Rat) / 549755813888)
def q11EdgeS000G018082E2LogY : Rat := ((358866709577 : Rat) / 2557889965129)
theorem q11EdgeS000G018082E2LogK_exact : logRed q11EdgeS000G018082E2LogArgument = q11EdgeS000G018082E2LogK := by
  have hBridge1 : q11EdgeS000G018082E2LogArgument = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28730545736790132441560170562543356561 : Int) * 10615372782916839407146478489118621041 + (-4763479128412837315207900413338654236 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082E2LogArgument.num = (10615372782916839407146478489118621041 : Int) ∧ q11EdgeS000G018082E2LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (28730545736790132441560170562543356561) (-4763479128412837315207900413338654236) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 10615372782916839407146478489118621041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10615372782916839407146478489118621041 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10615372782916839407146478489118621041 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8003222146852586527531286490753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10615372782916839407146478489118621041 : Int) * 8 * (8003222146852586527531286490753125000 : Int) = (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G018082E2LogArgument / pow2z (-3 : Int)) = N3.frac (10615372782916839407146478489118621041) (8003222146852586527531286490753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (8003222146852586527531286490753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8003222146852586527531286490753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (10615372782916839407146478489118621041 : Int) * 3 ≤ (4 : Int) * 8003222146852586527531286490753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166770238659827888685710495656636877 rfl
  have hBridge43 : (q11EdgeS000G018082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (8003222146852586527531286490753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8003222146852586527531286490753124999 rfl
  have hInt46 : (2 : Int) * 8003222146852586527531286490753125000 ≤ (10615372782916839407146478489118621041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15839674055045345166376862485849613123 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (122 : Int) - 125 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10615372782916839407146478489118621041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G018082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G018082E2LogDown_exact : rdn (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK) = q11EdgeS000G018082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G018082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G018082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G018082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G018082E2LogArgument = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := rfl
  have hInt11 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8003222146852586527531286490753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10615372782916839407146478489118621041 : Int) * 8 * (8003222146852586527531286490753125000 : Int) = (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK) = N3.frac (10615372782916839407146478489118621041) (8003222146852586527531286490753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (8003222146852586527531286490753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1458378337353 : Int) * 8003222146852586527531286490753125000 ≤ (10615372782916839407146478489118621041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358839784162018763331678053415509816 rfl
  have hInt19 : (10615372782916839407146478489118621041 : Int) * 1099511627776 < ((1458378337353 : Int)+1) * 8003222146852586527531286490753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7644382362690567764199608437337615183 rfl
  have hBridge20 : (rdn (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK)) = N3.frac (1458378337353) 1099511627776 := root129_rdn_cert (1458378337353 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G018082E2LogDown = N3.frac (1458378337353) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1458378337353 : Int) * 1099511627776 = (1458378337353 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK)) = q11EdgeS000G018082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G018082E2LogUp_exact : rup (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK) = q11EdgeS000G018082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G018082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G018082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G018082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G018082E2LogArgument = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := rfl
  have hInt18 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8003222146852586527531286490753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10615372782916839407146478489118621041 : Int) * 8 * (8003222146852586527531286490753125000 : Int) = (10615372782916839407146478489118621041 : Int) * 64025777174820692220250291926025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK) = N3.frac (10615372782916839407146478489118621041) (8003222146852586527531286490753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (8003222146852586527531286490753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1458378337354 : Int)-1) * 8003222146852586527531286490753125000 < (10615372782916839407146478489118621041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358839784162018763331678053415509815 rfl
  have hInt26 : (10615372782916839407146478489118621041 : Int) * 1099511627776 ≤ (1458378337354 : Int) * 8003222146852586527531286490753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7644382362690567764199608437337615184 rfl
  have hBridge27 : (rup (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK)) = N3.frac (1458378337354) 1099511627776 := root129_rup_cert (1458378337354 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G018082E2LogUp = N3.frac (729189168677) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1458378337354 : Int) * 549755813888 = (729189168677 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G018082E2LogArgument / pow2z q11EdgeS000G018082E2LogK)) = q11EdgeS000G018082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G018082E2LogY_exact : logCoordinate q11EdgeS000G018082E2LogDown = q11EdgeS000G018082E2LogY := by
  have hBridge1 : q11EdgeS000G018082E2LogDown = N3.frac (1458378337353) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1458378337353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (358866709577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082E2LogDown - (1 : Rat)) = N3.frac (358866709577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1458378337353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2557889965129 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082E2LogDown + (1 : Rat)) = N3.frac (2557889965129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358866709577 : Int) * 1099511627776 * (2557889965129 : Int) = (358866709577 : Int) * 1099511627776 * (2557889965129 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082E2LogDown - (1 : Rat)) / (q11EdgeS000G018082E2LogDown + (1 : Rat))) = N3.frac (358866709577) (2557889965129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082E2LogDown = ((q11EdgeS000G018082E2LogDown - (1 : Rat)) / (q11EdgeS000G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082E2LogDown = N3.frac (358866709577) (2557889965129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt23 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358866709577 : Int) * 2557889965129 = (358866709577 : Int) * 2557889965129 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082E2LogDown = q11EdgeS000G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082E2LogH0 : Rat := ((41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908 : Rat) / 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465)
def q11EdgeS000G018082E2LogH1 : Rat := ((2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867 : Rat) / 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865)
def q11EdgeS000G018082E2LogH2 : Rat := ((196870908264483992988574437720529317042562707017858627553030555647125412684128 : Rat) / 970497425805661099702112347136327257956023514767923373569794901746687121478265)
def q11EdgeS000G018082E2LogH3 : Rat := ((4303942725349700788359184295699520117661718704485455 : Rat) / 29666114401846095162349799246283701786726039810776533)
def q11EdgeS000G018082E2LogH4 : Rat := ((73129879647967610967523412 : Rat) / 647737306297056046762677459)
def q11EdgeS000G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082E2LogP1 : Rat := ((128785315242622863518929 : Rat) / 6542801073707636835986641)
def q11EdgeS000G018082E2LogP2 : Rat := ((16585657422141748867840413357394848616741307041 : Rat) / 42808245890109805429076189388576770255015930462881)
def q11EdgeS000G018082E2LogP3 : Rat := ((2135989119616672799699730326519348472598481756771819957486428104479089 : Rat) / 280085837173350966724996348379892426538534924896947582559825368469462372721)
def q11EdgeS000G018082E2LogP4 : Rat := ((275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681 : Rat) / 1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161)
def q11EdgeS000G018082E2LogP5 : Rat := ((35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649 : Rat) / 11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201)
def q11EdgeS000G018082E2LogP6 : Rat := ((4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921 : Rat) / 78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841)
theorem q11EdgeS000G018082E2LogH6_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 6 0 = q11EdgeS000G018082E2LogH6 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082E2LogH5_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 5 1 = q11EdgeS000G018082E2LogH5 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6542801073707636835986641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH6)) = q11EdgeS000G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 5 0 q11EdgeS000G018082E2LogH6 q11EdgeS000G018082E2LogH5 q11EdgeS000G018082E2LogH6_exact hBridge32
theorem q11EdgeS000G018082E2LogH4_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 4 2 = q11EdgeS000G018082E2LogH4 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH4 = N3.frac (73129879647967610967523412) (647737306297056046762677459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71970811810784005195853051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (1 : Int) * (71970811810784005195853051 : Int) = (128785315242622863518929 : Int) * 6542801073707636835986641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH5) = N3.frac (128785315242622863518929) (71970811810784005195853051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71970811810784005195853051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647737306297056046762677459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71970811810784005195853051 + (128785315242622863518929 : Int) * 9) * (647737306297056046762677459 : Int) = (73129879647967610967523412 : Int) * 9 * 71970811810784005195853051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH5)) = N3.frac (73129879647967610967523412) (647737306297056046762677459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647737306297056046762677459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647737306297056046762677459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73129879647967610967523412 : Int) * 647737306297056046762677459 = (73129879647967610967523412 : Int) * 647737306297056046762677459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH5)) = q11EdgeS000G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 4 1 q11EdgeS000G018082E2LogH5 q11EdgeS000G018082E2LogH4 q11EdgeS000G018082E2LogH5_exact hBridge32
theorem q11EdgeS000G018082E2LogH3_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 3 3 = q11EdgeS000G018082E2LogH3 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH3 = N3.frac (4303942725349700788359184295699520117661718704485455) (29666114401846095162349799246283701786726039810776533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH4 = N3.frac (73129879647967610967523412) (647737306297056046762677459) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647737306297056046762677459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4238016343120870737478542749469100255246577115825219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (73129879647967610967523412 : Int) * (4238016343120870737478542749469100255246577115825219 : Int) = (9418054604118578697234506604345694630734512665748 : Int) * 6542801073707636835986641 * 647737306297056046762677459 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH4) = N3.frac (9418054604118578697234506604345694630734512665748) (4238016343120870737478542749469100255246577115825219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4238016343120870737478542749469100255246577115825219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29666114401846095162349799246283701786726039810776533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4238016343120870737478542749469100255246577115825219 + (9418054604118578697234506604345694630734512665748 : Int) * 7) * (29666114401846095162349799246283701786726039810776533 : Int) = (4303942725349700788359184295699520117661718704485455 : Int) * 7 * 4238016343120870737478542749469100255246577115825219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH4)) = N3.frac (4303942725349700788359184295699520117661718704485455) (29666114401846095162349799246283701786726039810776533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29666114401846095162349799246283701786726039810776533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29666114401846095162349799246283701786726039810776533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4303942725349700788359184295699520117661718704485455 : Int) * 29666114401846095162349799246283701786726039810776533 = (4303942725349700788359184295699520117661718704485455 : Int) * 29666114401846095162349799246283701786726039810776533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH4)) = q11EdgeS000G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 3 2 q11EdgeS000G018082E2LogH4 q11EdgeS000G018082E2LogH3 q11EdgeS000G018082E2LogH4_exact hBridge32
theorem q11EdgeS000G018082E2LogH2_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 2 4 = q11EdgeS000G018082E2LogH2 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH2 = N3.frac (196870908264483992988574437720529317042562707017858627553030555647125412684128) (970497425805661099702112347136327257956023514767923373569794901746687121478265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH3 = N3.frac (4303942725349700788359184295699520117661718704485455) (29666114401846095162349799246283701786726039810776533) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29666114401846095162349799246283701786726039810776533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194099485161132219940422469427265451591204702953584674713958980349337424295653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (4303942725349700788359184295699520117661718704485455 : Int) * (194099485161132219940422469427265451591204702953584674713958980349337424295653 : Int) = (554284620670354609630393658652773090271600812854790567814315059557597677695 : Int) * 6542801073707636835986641 * 29666114401846095162349799246283701786726039810776533 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH3) = N3.frac (554284620670354609630393658652773090271600812854790567814315059557597677695) (194099485161132219940422469427265451591204702953584674713958980349337424295653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194099485161132219940422469427265451591204702953584674713958980349337424295653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (970497425805661099702112347136327257956023514767923373569794901746687121478265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194099485161132219940422469427265451591204702953584674713958980349337424295653 + (554284620670354609630393658652773090271600812854790567814315059557597677695 : Int) * 5) * (970497425805661099702112347136327257956023514767923373569794901746687121478265 : Int) = (196870908264483992988574437720529317042562707017858627553030555647125412684128 : Int) * 5 * 194099485161132219940422469427265451591204702953584674713958980349337424295653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH3)) = N3.frac (196870908264483992988574437720529317042562707017858627553030555647125412684128) (970497425805661099702112347136327257956023514767923373569794901746687121478265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (970497425805661099702112347136327257956023514767923373569794901746687121478265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (970497425805661099702112347136327257956023514767923373569794901746687121478265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196870908264483992988574437720529317042562707017858627553030555647125412684128 : Int) * 970497425805661099702112347136327257956023514767923373569794901746687121478265 = (196870908264483992988574437720529317042562707017858627553030555647125412684128 : Int) * 970497425805661099702112347136327257956023514767923373569794901746687121478265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH3)) = q11EdgeS000G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 2 3 q11EdgeS000G018082E2LogH3 q11EdgeS000G018082E2LogH2 q11EdgeS000G018082E2LogH3_exact hBridge32
theorem q11EdgeS000G018082E2LogH1_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 1 5 = q11EdgeS000G018082E2LogH1 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH1 = N3.frac (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867) (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH2 = N3.frac (196870908264483992988574437720529317042562707017858627553030555647125412684128) (970497425805661099702112347136327257956023514767923373569794901746687121478265) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (970497425805661099702112347136327257956023514767923373569794901746687121478265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (196870908264483992988574437720529317042562707017858627553030555647125412684128 : Int) * (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) = (25354081982943057856192841514126520427999267798725448772167794649877392592083398537206793297225858912 : Int) * 6542801073707636835986641 * 970497425805661099702112347136327257956023514767923373569794901746687121478265 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH2) = N3.frac (25354081982943057856192841514126520427999267798725448772167794649877392592083398537206793297225858912) (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 + (25354081982943057856192841514126520427999267798725448772167794649877392592083398537206793297225858912 : Int) * 3) * (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) = (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867 : Int) * 3 * 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH2)) = N3.frac (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867) (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867 : Int) * 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 = (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867 : Int) * 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH2)) = q11EdgeS000G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 1 4 q11EdgeS000G018082E2LogH2 q11EdgeS000G018082E2LogH1 q11EdgeS000G018082E2LogH2_exact hBridge32
theorem q11EdgeS000G018082E2LogH0_exact : hsum (q11EdgeS000G018082E2LogY ^ 2) 0 6 = q11EdgeS000G018082E2LogH0 := by
  have hBridge1 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt2 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge6 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge8 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E2LogH0 = N3.frac (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908) (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E2LogH1 = N3.frac (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867) (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865) := rfl
  have hInt19 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128785315242622863518929 : Int) * (2141944615180202077968072355374211839710326668422712950727891786572459083824320480607452824668463144867 : Int) * (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) = (275851012498220842408743824515669836223762460966720563241081441070355961455595654538055447316954782817231668974996205523687443 : Int) * 6542801073707636835986641 * 6349771599591777060335638541580255957846982201871962505867171975767745073696711246210738094113711857865 := rfl
  have hBridge23 : ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH1) = N3.frac (275851012498220842408743824515669836223762460966720563241081441070355961455595654538055447316954782817231668974996205523687443) (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 + (275851012498220842408743824515669836223762460966720563241081441070355961455595654538055447316954782817231668974996205523687443 : Int) * 1) * (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) = (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908 : Int) * 1 * 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH1)) = N3.frac (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908) (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908 : Int) * 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 = (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908 : Int) * 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082E2LogY ^ 2) * q11EdgeS000G018082E2LogH1)) = q11EdgeS000G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 0 5 q11EdgeS000G018082E2LogH1 q11EdgeS000G018082E2LogH0 q11EdgeS000G018082E2LogH1_exact hBridge32
theorem q11EdgeS000G018082E2LogP0_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082E2LogP0 := by
  have hBridge1 : q11EdgeS000G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082E2LogP1_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082E2LogP1 := by
  have hBridge1 : q11EdgeS000G018082E2LogP1 = N3.frac (128785315242622863518929) (6542801073707636835986641) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128785315242622863518929 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 1 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP0 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128785315242622863518929 : Int) * 6542801073707636835986641 = (128785315242622863518929 : Int) * 6542801073707636835986641 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP0 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 0 q11EdgeS000G018082E2LogP0 q11EdgeS000G018082E2LogP1 q11EdgeS000G018082E2LogP0_exact hBridge19
theorem q11EdgeS000G018082E2LogP2_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082E2LogP2 := by
  have hBridge1 : q11EdgeS000G018082E2LogP2 = N3.frac (16585657422141748867840413357394848616741307041) (42808245890109805429076189388576770255015930462881) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP1 = N3.frac (128785315242622863518929) (6542801073707636835986641) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42808245890109805429076189388576770255015930462881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128785315242622863518929 : Int) * (128785315242622863518929 : Int) * (42808245890109805429076189388576770255015930462881 : Int) = (16585657422141748867840413357394848616741307041 : Int) * 6542801073707636835986641 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP1 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (16585657422141748867840413357394848616741307041) (42808245890109805429076189388576770255015930462881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42808245890109805429076189388576770255015930462881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42808245890109805429076189388576770255015930462881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16585657422141748867840413357394848616741307041 : Int) * 42808245890109805429076189388576770255015930462881 = (16585657422141748867840413357394848616741307041 : Int) * 42808245890109805429076189388576770255015930462881 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP1 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 1 q11EdgeS000G018082E2LogP1 q11EdgeS000G018082E2LogP2 q11EdgeS000G018082E2LogP1_exact hBridge19
theorem q11EdgeS000G018082E2LogP3_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082E2LogP3 := by
  have hBridge1 : q11EdgeS000G018082E2LogP3 = N3.frac (2135989119616672799699730326519348472598481756771819957486428104479089) (280085837173350966724996348379892426538534924896947582559825368469462372721) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP2 = N3.frac (16585657422141748867840413357394848616741307041) (42808245890109805429076189388576770255015930462881) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (42808245890109805429076189388576770255015930462881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280085837173350966724996348379892426538534924896947582559825368469462372721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16585657422141748867840413357394848616741307041 : Int) * (128785315242622863518929 : Int) * (280085837173350966724996348379892426538534924896947582559825368469462372721 : Int) = (2135989119616672799699730326519348472598481756771819957486428104479089 : Int) * 42808245890109805429076189388576770255015930462881 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP2 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (2135989119616672799699730326519348472598481756771819957486428104479089) (280085837173350966724996348379892426538534924896947582559825368469462372721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280085837173350966724996348379892426538534924896947582559825368469462372721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280085837173350966724996348379892426538534924896947582559825368469462372721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2135989119616672799699730326519348472598481756771819957486428104479089 : Int) * 280085837173350966724996348379892426538534924896947582559825368469462372721 = (2135989119616672799699730326519348472598481756771819957486428104479089 : Int) * 280085837173350966724996348379892426538534924896947582559825368469462372721 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP2 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 2 q11EdgeS000G018082E2LogP2 q11EdgeS000G018082E2LogP3 q11EdgeS000G018082E2LogP2_exact hBridge19
theorem q11EdgeS000G018082E2LogP4_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082E2LogP4 := by
  have hBridge1 : q11EdgeS000G018082E2LogP4 = N3.frac (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681) (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP3 = N3.frac (2135989119616672799699730326519348472598481756771819957486428104479089) (280085837173350966724996348379892426538534924896947582559825368469462372721) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (280085837173350966724996348379892426538534924896947582559825368469462372721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2135989119616672799699730326519348472598481756771819957486428104479089 : Int) * (128785315242622863518929 : Int) * (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 : Int) = (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681 : Int) * 280085837173350966724996348379892426538534924896947582559825368469462372721 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP3 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681) (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681 : Int) * 1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 = (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681 : Int) * 1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP3 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 3 q11EdgeS000G018082E2LogP3 q11EdgeS000G018082E2LogP4 q11EdgeS000G018082E2LogP3_exact hBridge19
theorem q11EdgeS000G018082E2LogP5_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082E2LogP5 := by
  have hBridge1 : q11EdgeS000G018082E2LogP5 = N3.frac (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649) (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP4 = N3.frac (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681) (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275084032124645682407934990566781658061794851494491893166482387025931616848889346641036175681 : Int) * (128785315242622863518929 : Int) * (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 : Int) = (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649 : Int) * 1832545916188103047715912999013060882495521558981807361000626832833404061672932538588957602918820161 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP4 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649) (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649 : Int) * 11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 = (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649 : Int) * 11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP4 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 4 q11EdgeS000G018082E2LogP4 q11EdgeS000G018082E2LogP5 q11EdgeS000G018082E2LogP4_exact hBridge19
theorem q11EdgeS000G018082E2LogP6_exact : (q11EdgeS000G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082E2LogP6 := by
  have hBridge1 : q11EdgeS000G018082E2LogP6 = N3.frac (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921) (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841) := rfl
  have hBridge2 : q11EdgeS000G018082E2LogP5 = N3.frac (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649) (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201) := rfl
  have hBridge3 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hInt4 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge8 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge10 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge9.trans hBridge8
  have hInt11 : (11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35426783795384289054710456292477185025168394709765496050994373996613792452638644646386275463497854508381456312965649 : Int) * (128785315242622863518929 : Int) * (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 : Int) = (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921 : Int) * 11989983388054065684361835209750591515864462017611485168872615465528543126423544779988407113917413638169441131965658077469201 * 6542801073707636835986641 := rfl
  have hBridge15 : (q11EdgeS000G018082E2LogP5 * (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921) (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921 : Int) * 78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 = (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921 : Int) * 78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 := rfl
  have hBridge19 : (q11EdgeS000G018082E2LogP5 * (q11EdgeS000G018082E2LogY ^ 2)) = q11EdgeS000G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2LogY ^ 2) 5 q11EdgeS000G018082E2LogP5 q11EdgeS000G018082E2LogP6 q11EdgeS000G018082E2LogP5_exact hBridge19
def q11EdgeS000G018082E2LogPositive : QI := ⟨((-1975803216995 : Rat) / 1099511627776), ((-1975803216957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082E2LogPositive_exact : logPos q11EdgeS000G018082E2LogArgument q11EdgeS000G018082E2LogK = q11EdgeS000G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082E2LogArgument q11EdgeS000G018082E2LogK q11EdgeS000G018082E2LogDown q11EdgeS000G018082E2LogUp q11EdgeS000G018082E2LogY q11EdgeS000G018082E2LogH0 q11EdgeS000G018082E2LogP6 q11EdgeS000G018082E2LogPositive
    q11EdgeS000G018082E2LogDown_exact q11EdgeS000G018082E2LogUp_exact q11EdgeS000G018082E2LogY_exact q11EdgeS000G018082E2LogH0_exact q11EdgeS000G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2LogDown = N3.frac (1458378337353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082E2LogUp = N3.frac (729189168677) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G018082E2LogY = N3.frac (358866709577) (2557889965129) := rfl
  have hBridge7 : q11EdgeS000G018082E2LogH0 = N3.frac (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908) (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465) := rfl
  have hBridge8 : q11EdgeS000G018082E2LogP6 = N3.frac (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921) (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1458378337353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458378337352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2557889965129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557889965128 rfl
  have hInt15 : (0 : Int) * 2557889965129 ≤ (358866709577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358866709577 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358866709577 : Int) * (41821143452105558438722502826301469438694123351990516673384694029126757894513178317197886097040793039074345191236001443954468908 : Int) * (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) = (15008216141404820649376429972660891110104185171095394491885721157747638204249852764957067374425064314675256248654736655854361036018512331916 : Int) * 2557889965129 * 41545292439607337596313759001785799602470360891023796110143612588056401933057582662659830649723838256257113522261005238430781465 := rfl
  have hBridge21 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0) = N3.frac (15008216141404820649376429972660891110104185171095394491885721157747638204249852764957067374425064314675256248654736655854361036018512331916) (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15008216141404820649376429972660891110104185171095394491885721157747638204249852764957067374425064314675256248654736655854361036018512331916 : Int) * (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) = (30016432282809641298752859945321782220208370342190788983771442315495276408499705529914134748850128629350512497309473311708722072037024663832 : Int) * 1 * 106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) = N3.frac (30016432282809641298752859945321782220208370342190788983771442315495276408499705529914134748850128629350512497309473311708722072037024663832) (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200661546857534568793029480326926121577752179719897478189470027424997256145325452231883072315435574554416298105238986808703915930288049123480731268843297573320489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358866709577 : Int) * (4562449519120808941664066231248794680368617007127459114581535127233064310555340565793698669444522179251160986602464259585465524064038269921 : Int) * (200661546857534568793029480326926121577752179719897478189470027424997256145325452231883072315435574554416298105238986808703915930288049123480731268843297573320489 : Int) = (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 2557889965129 * 78448076185096870249910059780342319715886613784243883614947668962245217944391059494639608408889107577256398215617891694136736605768892056831124943841 := rfl
  have hBridge31 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) = N3.frac (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417) (200661546857534568793029480326926121577752179719897478189470027424997256145325452231883072315435574554416298105238986808703915930288049123480731268843297573320489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2557889965129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (358866709577 : Int) * (358866709577 : Int) * (6542801073707636835986641 : Int) = (128785315242622863518929 : Int) * 2557889965129 * 2557889965129 := rfl
  have hBridge36 : (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) = N3.frac (128785315242622863518929) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082E2LogY ^ 2) = (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogY) := pow_two q11EdgeS000G018082E2LogY
  have hBridge38 : (q11EdgeS000G018082E2LogY ^ 2) = N3.frac (128785315242622863518929) (6542801073707636835986641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6542801073707636835986641 - (128785315242622863518929 : Int) * 1) * (6542801073707636835986641 : Int) = (6414015758465013972467712 : Int) * 1 * 6542801073707636835986641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2)) = N3.frac (6414015758465013972467712) (6542801073707636835986641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (200661546857534568793029480326926121577752179719897478189470027424997256145325452231883072315435574554416298105238986808703915930288049123480731268843297573320489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6542801073707636835986641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196711822530293822460137853453302558742410624831702298747827768960924541634494636450118273103900501160836908972244204670212534012118499722628628566196989301096448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6414015758465013972467712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 6542801073707636835986641 * (196711822530293822460137853453302558742410624831702298747827768960924541634494636450118273103900501160836908972244204670212534012118499722628628566196989301096448 : Int) = (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 200661546857534568793029480326926121577752179719897478189470027424997256145325452231883072315435574554416298105238986808703915930288049123480731268843297573320489 * (6414015758465013972467712 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))) = N3.frac (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417) (196711822530293822460137853453302558742410624831702298747827768960924541634494636450118273103900501160836908972244204670212534012118499722628628566196989301096448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (196711822530293822460137853453302558742410624831702298747827768960924541634494636450118273103900501160836908972244204670212534012118499722628628566196989301096448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * (98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 : Int) = (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 1 * 196711822530293822460137853453302558742410624831702298747827768960924541634494636450118273103900501160836908972244204670212534012118499722628628566196989301096448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2)))) = N3.frac (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417) (98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G018082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G018082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G018082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G018082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((729189168677 : Int) * 1099511627776 - (1458378337353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1458378337353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1458378337353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1458378337353 : Int) = (1 : Int) * 1099511627776 * (1458378337353 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) / q11EdgeS000G018082E2LogDown) = N3.frac (1) (1458378337353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30016432282809641298752859945321782220208370342190788983771442315495276408499705529914134748850128629350512497309473311708722072037024663832 : Int) * 98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 - (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985) * (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) = (4583949277702201078122788633871134252999120684472365197204584275990336916516290668073819712993802867676863148910745071738210907676493050041976062841226222882419347 : Int) * 106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 * 98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) = N3.frac (4583949277702201078122788633871134252999120684472365197204584275990336916516290668073819712993802867676863148910745071738210907676493050041976062841226222882419347) (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4583949277702201078122788633871134252999120684472365197204584275990336916516290668073819712993802867676863148910745071738210907676493050041976062841226222882419347 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) * (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Int) = (-2781175270251652496591864732659773440454347806322621675867618175857534787753712977340991958194030563736247264165465856329865445691985957491454375547486661797670600744951602950109 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogK : Rat) * L2.hi)) = N3.frac (-2781175270251652496591864732659773440454347806322621675867618175857534787753712977340991958194030563736247264165465856329865445691985957491454375547486661797670600744951602950109) (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30016432282809641298752859945321782220208370342190788983771442315495276408499705529914134748850128629350512497309473311708722072037024663832 : Int) * 98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 + (1637311246538050650845463191306454122591147022801952809094473332391571833527827138411014120904198664814861525119139329397179594634635326561553041733417 : Int) * 106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985) * (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) = (4583949278242513789480345348650137106130250544927443714729228702991513116205509373138002668669437527575248708299649375027526886377562316271405720606538726654446957 : Int) * 106268286629621320102687531692020788793890293481796903201284451046045675382433868309339989191011154050777544273514397054566197932189069533985 * 98355911265146911230068926726651279371205312415851149373913884480462270817247318225059136551950250580418454486122102335106267006059249861314314283098494650548224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) = N3.frac (4583949278242513789480345348650137106130250544927443714729228702991513116205509373138002668669437527575248708299649375027526886377562316271405720606538726654446957) (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1458378337353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4583949278242513789480345348650137106130250544927443714729228702991513116205509373138002668669437527575248708299649375027526886377562316271405720606538726654446957 : Int) * 1458378337353 + (1 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) * (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) = (4583949278253641714891116917648668527029583246355786744857775072102396942123950922325410778561006559253307653002291538252540193241337293431593207188472697807015277 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 * 1458378337353 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) / q11EdgeS000G018082E2LogDown)) = N3.frac (4583949278253641714891116917648668527029583246355786744857775072102396942123950922325410778561006559253307653002291538252540193241337293431593207188472697807015277) (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4583949278253641714891116917648668527029583246355786744857775072102396942123950922325410778561006559253307653002291538252540193241337293431593207188472697807015277 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960) * (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Int) = (-2781175270199063019356355388572765727604793107320058778095598081390571368359434677335134501069154435148729642487613050185948703316090010602960384981686395187911602296566959886371 : Int) * 16228725358749240352961372909897461096248876548615439646695790939276274684845807507134757531071791345769044990210146885292534055999776227116861856711251617340456960 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) / q11EdgeS000G018082E2LogDown)) + ((q11EdgeS000G018082E2LogK : Rat) * L2.lo)) = N3.frac (-2781175270199063019356355388572765727604793107320058778095598081390571368359434677335134501069154435148729642487613050185948703316090010602960384981686395187911602296566959886371) (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1975803216995 : Int) * 1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 ≤ (-2781175270251652496591864732659773440454347806322621675867618175857534787753712977340991958194030563736247264165465856329865445691985957491454375547486661797670600744951602950109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590323023900364620625931235910316277966587661141871829110964172983059530354129908361977664623282835157905500110908165103206625709905136267841770884324029378464825985209693372416 rfl
  have hInt114 : (-2781175270251652496591864732659773440454347806322621675867618175857534787753712977340991958194030563736247264165465856329865445691985957491454375547486661797670600744951602950109 : Int) * 1099511627776 < ((-1975803216995 : Int)+1) * 1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957368832364630987986260241855478580608172446720165795886727071073286856063812854693323766181140625398987370812148140333169379081333288712022526668857773117535174014790306627583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogK : Rat) * L2.hi))) = N3.frac (-1975803216995) 1099511627776 := root129_rdn_cert (-1975803216995 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1975803216957 : Int)-1) * 1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 < (-2781175270199063019356355388572765727604793107320058778095598081390571368359434677335134501069154435148729642487613050185948703316090010602960384981686395187911602296566959886371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148466061199302527538777486856585007758118995383777519348628456948144813084650693316505770486202680652952447785095993897884678202953344209901137607494688073322038756525792559103 rfl
  have hInt118 : (-2781175270199063019356355388572765727604793107320058778095598081390571368359434677335134501069154435148729642487613050185948703316090010602960384981686395187911602296566959886371 : Int) * 1099511627776 ≤ (-1975803216957 : Int) * 1547691856264995608612191477765794858574760107862037624997691244056346386417942763055301430804423460556892870923056305436376004791238424979864297553181802496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399225795065693081073413990909209850816641112478260105649062787108201573333292069738795660318220779903940423137960311538491326588285080769963159945687114422677961243474207440896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) / q11EdgeS000G018082E2LogDown)) + ((q11EdgeS000G018082E2LogK : Rat) * L2.lo))) = N3.frac (-1975803216957) 1099511627776 := root129_rup_cert (-1975803216957 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082E2LogPositive.lo = N3.frac (-1975803216995) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G018082E2LogPositive.hi = N3.frac (-1975803216957) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1975803216995 : Int) * 1099511627776 = (-1975803216995 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogK : Rat) * L2.hi))) = q11EdgeS000G018082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1975803216957 : Int) * 1099511627776 = (-1975803216957 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082E2LogY * q11EdgeS000G018082E2LogP6) / ((1 : Rat) - (q11EdgeS000G018082E2LogY ^ 2))))) + ((q11EdgeS000G018082E2LogUp - q11EdgeS000G018082E2LogDown) / q11EdgeS000G018082E2LogDown)) + ((q11EdgeS000G018082E2LogK : Rat) * L2.lo))) = q11EdgeS000G018082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082E2LogValue : QI := ⟨((-1975803216995 : Rat) / 1099511627776), ((-1975803216957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082E2LogValue_exact : logI q11EdgeS000G018082E2LogArgument = q11EdgeS000G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082E2LogArgument q11EdgeS000G018082E2LogK q11EdgeS000G018082E2LogPositive q11EdgeS000G018082E2LogValue q11EdgeS000G018082E2LogK_exact q11EdgeS000G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2LogArgument = N3.frac (10615372782916839407146478489118621041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (10615372782916839407146478489118621041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10615372782916839407146478489118621040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082E2LogPositive.lo = N3.frac (-1975803216995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082E2LogPositive.hi = N3.frac (-1975803216957) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082E2LogValue.lo = N3.frac (-1975803216995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082E2LogValue.hi = N3.frac (-1975803216957) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1975803216995 : Int) * 1099511627776 = (-1975803216995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082E2LogPositive.lo = q11EdgeS000G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1975803216957 : Int) * 1099511627776 = (-1975803216957 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082E2LogPositive.hi = q11EdgeS000G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082E2AtanMagnitude : Rat := ((3247736218659051929 : Rat) / 259965838000000000)
def q11EdgeS000G018082E2AtanReduced : Rat := ((259965838000000000 : Rat) / 3247736218659051929)
def q11EdgeS000G018082E2AtanRatio : Rat := ((259965838000000000 : Rat) / 3247736218659051929)
def q11EdgeS000G018082E2AtanDown : Rat := ((44005338251 : Rat) / 549755813888)
def q11EdgeS000G018082E2AtanUp : Rat := ((88010676503 : Rat) / 1099511627776)
def q11EdgeS000G018082E2AtanIndex : Nat := 0
theorem q11EdgeS000G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082E2AtanArgument = q11EdgeS000G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082E2AtanArgument = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (3247736218659051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3247736218659051929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082E2AtanMagnitude = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3247736218659051929 : Int) * 259965838000000000 = (3247736218659051929 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082E2AtanArgument = q11EdgeS000G018082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082E2AtanMagnitude = q11EdgeS000G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G018082E2AtanMagnitude = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (3247736218659051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987770380659051928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (3247736218659051929 : Int) = (259965838000000000 : Int) * 1 * (3247736218659051929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082E2AtanMagnitude) = N3.frac (259965838000000000) (3247736218659051929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082E2AtanReduced = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hInt14 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 3247736218659051929 = (259965838000000000 : Int) * 3247736218659051929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082E2AtanMagnitude) = q11EdgeS000G018082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082E2AtanIndex_exact : atIdx q11EdgeS000G018082E2AtanReduced = q11EdgeS000G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G018082E2AtanReduced = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3247736218659051929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3247736218659051928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 3247736218659051929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168009514659051928 rfl
  have hBridge13 : q11EdgeS000G018082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082E2AtanIndex]
theorem q11EdgeS000G018082E2AtanRatio_exact : (q11EdgeS000G018082E2AtanReduced - (q11EdgeS000G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082E2AtanReduced * ((q11EdgeS000G018082E2AtanIndex : Rat) / 4)) = q11EdgeS000G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G018082E2AtanReduced = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 3247736218659051929) * (3247736218659051929 : Int) = (259965838000000000 : Int) * 3247736218659051929 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082E2AtanReduced - ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (3247736218659051929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3247736218659051929 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082E2AtanReduced * ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082E2AtanReduced * ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (3247736218659051929 : Int) = (259965838000000000 : Int) * 3247736218659051929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082E2AtanReduced - ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082E2AtanReduced * ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (3247736218659051929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082E2AtanRatio = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hInt35 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3247736218659051929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 3247736218659051929 = (259965838000000000 : Int) * 3247736218659051929 := rfl
  have hBridge38 : ((q11EdgeS000G018082E2AtanReduced - ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082E2AtanReduced * ((q11EdgeS000G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082E2AtanDown_exact : rdn q11EdgeS000G018082E2AtanRatio = q11EdgeS000G018082E2AtanDown := by
  have hBridge1 : q11EdgeS000G018082E2AtanRatio = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hInt2 : 0 < (3247736218659051929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88010676502 : Int) * 3247736218659051929 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1301360730761927642 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((88010676502 : Int)+1) * 3247736218659051929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1946375487897124286 rfl
  have hBridge5 : (rdn q11EdgeS000G018082E2AtanRatio) = N3.frac (88010676502) 1099511627776 := root129_rdn_cert (88010676502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88010676502 : Int) * 549755813888 = (44005338251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082E2AtanRatio) = q11EdgeS000G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082E2AtanUp_exact : rup q11EdgeS000G018082E2AtanRatio = q11EdgeS000G018082E2AtanUp := by
  have hBridge1 : q11EdgeS000G018082E2AtanRatio = N3.frac (259965838000000000) (3247736218659051929) := rfl
  have hInt2 : 0 < (3247736218659051929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88010676503 : Int)-1) * 3247736218659051929 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301360730761927641 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (88010676503 : Int) * 3247736218659051929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1946375487897124287 rfl
  have hBridge5 : (rup q11EdgeS000G018082E2AtanRatio) = N3.frac (88010676503) 1099511627776 := root129_rup_cert (88010676503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082E2AtanUp = N3.frac (88010676503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88010676503 : Int) * 1099511627776 = (88010676503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082E2AtanRatio) = q11EdgeS000G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082E2AtanH0 : Rat := ((1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G018082E2AtanH1 : Rat := ((1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G018082E2AtanH2 : Rat := ((2720645291468036859055631788334492560858710093094150119056150485569936331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G018082E2AtanH3 : Rat := ((8998212445225310345407653149779456031510476397839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G018082E2AtanH4 : Rat := ((3307117775788965916790975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082E2AtanP1 : Rat := ((1936469794584923739001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082E2AtanP2 : Rat := ((3749915265339776741080088252034909968478001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082E2AtanP3 : Rat := ((7261597643583387263744819067003002083038455075544353394134217001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082E2AtanP4 : Rat := ((14061864497228288201251799281484757738936680315920273080656257106987639023456420956001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082E2AtanP5 : Rat := ((27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082E2AtanP6 : Rat := ((52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082E2AtanH6_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 6 0 = q11EdgeS000G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082E2AtanH5_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 5 1 = q11EdgeS000G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1936469794584923739001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH6)) = q11EdgeS000G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 5 0 q11EdgeS000G018082E2AtanH6 q11EdgeS000G018082E2AtanH5 q11EdgeS000G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_682e48fcc4329b0a : q11EdgeS000G018082E2AtanH4 = N3.frac (3307117775788965916790975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanH4_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 4 2 = q11EdgeS000G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH4 = N3.frac (3307117775788965916790975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_682e48fcc4329b0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1936469794584923739001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1936469794584923739001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH5) = N3.frac (-1936469794584923739001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1936469794584923739001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307117775788965916790975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH5)) = N3.frac (3307117775788965916790975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307117775788965916790975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307117775788965916790975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH5)) = q11EdgeS000G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 4 1 q11EdgeS000G018082E2AtanH5 q11EdgeS000G018082E2AtanH4 q11EdgeS000G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09c78df4e6148638 : q11EdgeS000G018082E2AtanH3 = N3.frac (8998212445225310345407653149779456031510476397839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanH3_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 3 3 = q11EdgeS000G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH3 = N3.frac (8998212445225310345407653149779456031510476397839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09c78df4e6148638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH4 = N3.frac (3307117775788965916790975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_682e48fcc4329b0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1936469794584923739001 : Int) * (3307117775788965916790975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6404133679950208711092393236077878944372315975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH4) = N3.frac (-6404133679950208711092393236077878944372315975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6404133679950208711092393236077878944372315975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998212445225310345407653149779456031510476397839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH4)) = N3.frac (8998212445225310345407653149779456031510476397839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998212445225310345407653149779456031510476397839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998212445225310345407653149779456031510476397839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH4)) = q11EdgeS000G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 3 2 q11EdgeS000G018082E2AtanH4 q11EdgeS000G018082E2AtanH3 q11EdgeS000G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_075ea4c81345746a : q11EdgeS000G018082E2AtanH2 = N3.frac (2720645291468036859055631788334492560858710093094150119056150485569936331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanH2_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 2 4 = q11EdgeS000G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH2 = N3.frac (2720645291468036859055631788334492560858710093094150119056150485569936331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_075ea4c81345746a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH3 = N3.frac (8998212445225310345407653149779456031510476397839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09c78df4e6148638
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1936469794584923739001 : Int) * (8998212445225310345407653149779456031510476397839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2489252372205280153706306625441903662385811977064591357641821410916977 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH3) = N3.frac (-2489252372205280153706306625441903662385811977064591357641821410916977) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2489252372205280153706306625441903662385811977064591357641821410916977 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720645291468036859055631788334492560858710093094150119056150485569936331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH3)) = N3.frac (2720645291468036859055631788334492560858710093094150119056150485569936331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720645291468036859055631788334492560858710093094150119056150485569936331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720645291468036859055631788334492560858710093094150119056150485569936331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH3)) = q11EdgeS000G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 2 3 q11EdgeS000G018082E2AtanH3 q11EdgeS000G018082E2AtanH2 q11EdgeS000G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96e522569f7d881d : q11EdgeS000G018082E2AtanH1 = N3.frac (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanH1_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 1 5 = q11EdgeS000G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH1 = N3.frac (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96e522569f7d881d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH2 = N3.frac (2720645291468036859055631788334492560858710093094150119056150485569936331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_075ea4c81345746a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1936469794584923739001 : Int) * (2720645291468036859055631788334492560858710093094150119056150485569936331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5268447428707549310420815887576050603919522400233245954584266281983327422569974669206031545331 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH2) = N3.frac (-5268447428707549310420815887576050603919522400233245954584266281983327422569974669206031545331) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5268447428707549310420815887576050603919522400233245954584266281983327422569974669206031545331 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH2)) = N3.frac (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH2)) = q11EdgeS000G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 1 4 q11EdgeS000G018082E2AtanH2 q11EdgeS000G018082E2AtanH1 q11EdgeS000G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82c7a0e61192c71c : q11EdgeS000G018082E2AtanH0 = N3.frac (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanH0_exact : hsum (-q11EdgeS000G018082E2AtanDown ^ 2) 0 6 = q11EdgeS000G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge8 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (-1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E2AtanH0 = N3.frac (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82c7a0e61192c71c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E2AtanH1 = N3.frac (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96e522569f7d881d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1936469794584923739001 : Int) * (1371441946817191527233245518167018085761104876774953109675344895009681730209483504837781251050509 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2655755905038234783755030598051516255246558984662963976032775475056104773317622923188746289277590528158545183384201509 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH1) = N3.frac (-2655755905038234783755030598051516255246558984662963976032775475056104773317622923188746289277590528158545183384201509) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2655755905038234783755030598051516255246558984662963976032775475056104773317622923188746289277590528158545183384201509 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH1)) = N3.frac (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082E2AtanDown ^ 2)) * q11EdgeS000G018082E2AtanH1)) = q11EdgeS000G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E2AtanDown ^ 2) 0 5 q11EdgeS000G018082E2AtanH1 q11EdgeS000G018082E2AtanH0 q11EdgeS000G018082E2AtanH1_exact hBridge33
theorem q11EdgeS000G018082E2AtanP0_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_641e956f75457211 : q11EdgeS000G018082E2AtanP1 = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP1_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP1 = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_641e956f75457211
  have hBridge2 : q11EdgeS000G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP0 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1936469794584923739001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1936469794584923739001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP0 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 0 q11EdgeS000G018082E2AtanP0 q11EdgeS000G018082E2AtanP1 q11EdgeS000G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a00d229c446f452 : q11EdgeS000G018082E2AtanP2 = N3.frac (3749915265339776741080088252034909968478001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP2_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP2 = N3.frac (3749915265339776741080088252034909968478001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a00d229c446f452
  have hBridge2 : q11EdgeS000G018082E2AtanP1 = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_641e956f75457211
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1936469794584923739001 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3749915265339776741080088252034909968478001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP1 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (3749915265339776741080088252034909968478001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3749915265339776741080088252034909968478001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3749915265339776741080088252034909968478001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP1 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 1 q11EdgeS000G018082E2AtanP1 q11EdgeS000G018082E2AtanP2 q11EdgeS000G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af2f560ac650dd96 : q11EdgeS000G018082E2AtanP3 = N3.frac (7261597643583387263744819067003002083038455075544353394134217001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP3_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP3 = N3.frac (7261597643583387263744819067003002083038455075544353394134217001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af2f560ac650dd96
  have hBridge2 : q11EdgeS000G018082E2AtanP2 = N3.frac (3749915265339776741080088252034909968478001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a00d229c446f452
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3749915265339776741080088252034909968478001 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7261597643583387263744819067003002083038455075544353394134217001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP2 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (7261597643583387263744819067003002083038455075544353394134217001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7261597643583387263744819067003002083038455075544353394134217001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7261597643583387263744819067003002083038455075544353394134217001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP2 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 2 q11EdgeS000G018082E2AtanP2 q11EdgeS000G018082E2AtanP3 q11EdgeS000G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f902069e7ce4b3de : q11EdgeS000G018082E2AtanP4 = N3.frac (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP4_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP4 = N3.frac (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f902069e7ce4b3de
  have hBridge2 : q11EdgeS000G018082E2AtanP3 = N3.frac (7261597643583387263744819067003002083038455075544353394134217001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af2f560ac650dd96
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7261597643583387263744819067003002083038455075544353394134217001 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP3 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP3 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 3 q11EdgeS000G018082E2AtanP3 q11EdgeS000G018082E2AtanP4 q11EdgeS000G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69d3a311d4863ea0 : q11EdgeS000G018082E2AtanP5 = N3.frac (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP5_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP5 = N3.frac (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69d3a311d4863ea0
  have hBridge2 : q11EdgeS000G018082E2AtanP4 = N3.frac (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f902069e7ce4b3de
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14061864497228288201251799281484757738936680315920273080656257106987639023456420956001 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP4 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP4 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 4 q11EdgeS000G018082E2AtanP4 q11EdgeS000G018082E2AtanP5 q11EdgeS000G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51a119973f990fbf : q11EdgeS000G018082E2AtanP6 = N3.frac (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanP6_exact : (q11EdgeS000G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G018082E2AtanP6 = N3.frac (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51a119973f990fbf
  have hBridge2 : q11EdgeS000G018082E2AtanP5 = N3.frac (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_69d3a311d4863ea0
  have hBridge3 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44005338251 : Int) * (44005338251 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1936469794584923739001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E2AtanDown ^ 2) = (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanDown) := pow_two q11EdgeS000G018082E2AtanDown
  have hBridge10 : (q11EdgeS000G018082E2AtanDown ^ 2) = N3.frac (1936469794584923739001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27230375854428695183094889632489152037263448877863499825296891621333816054144205758133965621959515828695001 : Int) * (1936469794584923739001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E2AtanP5 * (q11EdgeS000G018082E2AtanDown ^ 2)) = N3.frac (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E2AtanP5 * (q11EdgeS000G018082E2AtanDown ^ 2)) = q11EdgeS000G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E2AtanDown ^ 2) 5 q11EdgeS000G018082E2AtanP5 q11EdgeS000G018082E2AtanP6 q11EdgeS000G018082E2AtanP5_exact hBridge19
def q11EdgeS000G018082E2AtanSeries : QI := ⟨((215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Rat) / (6435 * 2 ^ 507)), ((215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G018082E2AtanShifted : QI := ⟨((215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Rat) / (6435 * 2 ^ 507)), ((215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G018082E2AtanPositive : QI := ⟨((76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Rat) / (122737884521484375 * 2 ^ 507)), ((76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G018082E2AtanValue : QI := ⟨((1639285398891 : Rat) / 1099511627776), ((1639285398893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56e92188227f89ff : q11EdgeS000G018082E2AtanSeries.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7741c219c0c4c01 : q11EdgeS000G018082E2AtanSeries.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanSeries_exact : atser q11EdgeS000G018082E2AtanRatio = q11EdgeS000G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082E2AtanRatio q11EdgeS000G018082E2AtanDown q11EdgeS000G018082E2AtanUp q11EdgeS000G018082E2AtanH0 q11EdgeS000G018082E2AtanP6 q11EdgeS000G018082E2AtanSeries
    q11EdgeS000G018082E2AtanDown_exact q11EdgeS000G018082E2AtanUp_exact q11EdgeS000G018082E2AtanH0_exact q11EdgeS000G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2AtanDown = N3.frac (44005338251) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082E2AtanUp = N3.frac (88010676503) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082E2AtanH0 = N3.frac (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82c7a0e61192c71c
  have hBridge7 : q11EdgeS000G018082E2AtanP6 = N3.frac (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51a119973f990fbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44005338251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44005338251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44005338251 : Int) * (1245599800396738866661244959774498169089679581103682386464569159571448360947714009246415208665476536972595429549535729371 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (54813040541836577824746471487645680614571542719675531318044269893924379325483693902099842866515041315583169394703960330980850470121 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) = N3.frac (54813040541836577824746471487645680614571542719675531318044269893924379325483693902099842866515041315583169394703960330980850470121) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44005338251 : Int) * (52730800337295802608071535680320585083645216748453955664524243805120988911656167715896883325646218533384902346071716991357434001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) = N3.frac (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat)) = N3.frac (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((54813040541836577824746471487645680614571542719675531318044269893924379325483693902099842866515041315583169394703960330980850470121 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) - ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat))) = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((54813040541836577824746471487645680614571542719675531318044269893924379325483693902099842866515041315583169394703960330980850470121 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2320436705088646684410715910417522750724032891093926700316346829634340443037050016948428420581743629720667763715489367309027926857413272251 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215360924878482616683657176503954482528883200350012789426263818607266144081351433683842870891795670479065774563248293409672545148446873600761368077406807957 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) + ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat))) = N3.frac (215360924878482616683657176503954482528883200350012789426263818607266144081351433683842870891795670479065774563248293409672545148446873600761368077406807957) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88010676503 : Int) * 549755813888 - (44005338251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082E2AtanUp - q11EdgeS000G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((215360924878482616683657176503954482528883200350012789426263818607266144081351433683842870891795670479065774563248293409672545148446873600761368077406807957 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) + ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G018082E2AtanUp - q11EdgeS000G018082E2AtanDown)) = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082E2AtanSeries.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e92188227f89ff
  have hBridge52 : q11EdgeS000G018082E2AtanSeries.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7741c219c0c4c01
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) - ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat))) = q11EdgeS000G018082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanH0) + ((q11EdgeS000G018082E2AtanDown * q11EdgeS000G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G018082E2AtanUp - q11EdgeS000G018082E2AtanDown)) = q11EdgeS000G018082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56f8cde18cefc660 : q11EdgeS000G018082E2AtanShifted.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba433be10480f2a3 : q11EdgeS000G018082E2AtanShifted.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanShifted_exact : atanS q11EdgeS000G018082E2AtanReduced = q11EdgeS000G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082E2AtanReduced q11EdgeS000G018082E2AtanRatio q11EdgeS000G018082E2AtanIndex q11EdgeS000G018082E2AtanSeries q11EdgeS000G018082E2AtanShifted
    q11EdgeS000G018082E2AtanIndex_exact q11EdgeS000G018082E2AtanRatio_exact q11EdgeS000G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2AtanSeries.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e92188227f89ff
  have hBridge5 : q11EdgeS000G018082E2AtanSeries.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7741c219c0c4c01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082E2AtanSeries.lo) = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082E2AtanSeries.hi) = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082E2AtanShifted.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56f8cde18cefc660
  have hBridge17 : q11EdgeS000G018082E2AtanShifted.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba433be10480f2a3
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082E2AtanSeries.lo) = q11EdgeS000G018082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082E2AtanSeries.hi) = q11EdgeS000G018082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8c5547a1eeed4516 : q11EdgeS000G018082E2AtanPositive.lo = N3.frac (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e11d3af255d743f : q11EdgeS000G018082E2AtanPositive.hi = N3.frac (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E2AtanPositive_exact : atanP q11EdgeS000G018082E2AtanMagnitude = q11EdgeS000G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082E2AtanMagnitude q11EdgeS000G018082E2AtanReduced q11EdgeS000G018082E2AtanShifted q11EdgeS000G018082E2AtanPositive
    q11EdgeS000G018082E2AtanReduced_exact q11EdgeS000G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2AtanMagnitude = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (3247736218659051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987770380659051928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082E2AtanShifted.lo = N3.frac (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56f8cde18cefc660
  have hBridge24 : q11EdgeS000G018082E2AtanShifted.hi = N3.frac (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba433be10480f2a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215360924880934820287329467764811486700479761040624633792480748460266470623732936020183836683479529093960009284246033436743620785450316926383465259529119637 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082E2AtanShifted.hi) = N3.frac (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (215360924878480319451319138743736915920131887002489572633701635619832830897990095686804264212278891534929398637054869948586466813973237663113779238267279467 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082E2AtanShifted.lo) = N3.frac (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082E2AtanPositive.lo = N3.frac (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c5547a1eeed4516
  have hBridge46 : q11EdgeS000G018082E2AtanPositive.hi = N3.frac (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e11d3af255d743f
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082E2AtanShifted.hi) = q11EdgeS000G018082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082E2AtanShifted.lo) = q11EdgeS000G018082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082E2AtanValue_exact : atanI q11EdgeS000G018082E2AtanArgument = q11EdgeS000G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082E2AtanArgument q11EdgeS000G018082E2AtanMagnitude q11EdgeS000G018082E2AtanPositive q11EdgeS000G018082E2AtanValue
    q11EdgeS000G018082E2AtanMagnitude_exact q11EdgeS000G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2AtanArgument = N3.frac (3247736218659051929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (3247736218659051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3247736218659051929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082E2AtanPositive.lo = N3.frac (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c5547a1eeed4516
  have hBridge10 : q11EdgeS000G018082E2AtanPositive.hi = N3.frac (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e11d3af255d743f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1639285398891 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23172823664907536483623227645408042171991286448546275921639442377635650833475124041097644902006640286524067784874761080309709390548677515954057783274215106028751896444928 rfl
  have hInt13 : (76672774555377666823125821711169732279004548412182654128889345820070224933597803288044871619828085507652354301146179544688328471293598893401033050852975275978798722559103 : Int) * 1099511627776 < ((1639285398891 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28253613253577993139264652479312662282388819914459392829153965712448873043146166878516229717420101049574457147646843062620742381601645980867644060079384893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G018082E2AtanPositive.lo) = N3.frac (1639285398891) 1099511627776 := root129_rdn_cert (1639285398891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1639285398893 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23221000401549168967600160633982987575209476138124371087358808449263200968227615257766431715157026991209316159695645881637002587044671761525792560656063887170034410192895 rfl
  have hInt17 : (76672774555424482711520968289016908667894055600704036375045430480464080939357058268203614331816794943036377399050883966093498257582585531655466613525026030006181157557121 : Int) * 1099511627776 ≤ (1639285398893 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28205436516936360655287719490737716879170630224881297663434599640821322908393675661847442904269714344889208772825958261293449185105651735295909282697536112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G018082E2AtanPositive.hi) = N3.frac (1639285398893) 1099511627776 := root129_rup_cert (1639285398893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082E2AtanValue.lo = N3.frac (1639285398891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082E2AtanValue.hi = N3.frac (1639285398893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639285398891 : Int) * 1099511627776 = (1639285398891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082E2AtanPositive.lo) = q11EdgeS000G018082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639285398893 : Int) * 1099511627776 = (1639285398893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082E2AtanPositive.hi) = q11EdgeS000G018082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082E2 : EV := ⟨⟨((-793991289853 : Rat) / 1099511627776), ((-198497822461 : Rat) / 274877906944)⟩, ⟨((-1975803216995 : Rat) / 2199023255552), ((-1975803216957 : Rat) / 2199023255552)⟩, ⟨((1639285398891 : Rat) / 1099511627776), ((1639285398893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082E2AtU_exact : edge q11EdgeS000G018082E2U q11EdgeS000G018082Y = q11EdgeS000G018082E2 := by
  refine q11Edge082_exact q11EdgeS000G018082E2U q11EdgeS000G018082Y q11EdgeS000G018082E2LogArgument q11EdgeS000G018082E2AtanArgument q11EdgeS000G018082E2LogValue q11EdgeS000G018082E2AtanValue q11EdgeS000G018082E2
    q11EdgeS000G018082E2LogArgument_exact q11EdgeS000G018082E2AtanArgument_exact q11EdgeS000G018082E2LogValue_exact q11EdgeS000G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E2U = N3.frac (3247736218659051929) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (3247736218659051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3247736218659051929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082E2LogValue.lo = N3.frac (-1975803216995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082E2LogValue.hi = N3.frac (-1975803216957) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1975803216995 : Int) * (2199023255552 : Int) = (-1975803216995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) = N3.frac (-1975803216995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1975803216957 : Int) * (2199023255552 : Int) = (-1975803216957 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) = N3.frac (-1975803216957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082E2AtanValue.lo = N3.frac (1639285398891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082E2AtanValue.hi = N3.frac (1639285398893) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1975803216995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4174826472547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4174826472547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3247736218659051929 : Int) * (-4174826472547 : Int) * (17595728475687924425251880960000 : Int) = (-13558735141507502047218365893163 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (-13558735141507502047218365893163) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1639285398891 : Int) * (13746662871631190957228032 : Int) = (665872191318536071340625 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.lo) = N3.frac (665872191318536071340625) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1353517575052917263480913920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13558735141507502047218365893163 : Int) * 13746662871631190957228032 + (665872191318536071340625 : Int) * 17595728475687924425251880960000) * (1353517575052917263480913920000 : Int) = (-977416825893828913530951222551 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.lo)) = N3.frac (-977416825893828913530951222551) (1353517575052917263480913920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1975803216957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4174826472509 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4174826472509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3247736218659051929 : Int) * (-4174826472509 : Int) * (17595728475687924425251880960000 : Int) = (-13558735141384088070909321919861 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (-13558735141384088070909321919861) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1639285398893 : Int) * (13746662871631190957228032 : Int) = (665872191319348464584375 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.hi) = N3.frac (665872191319348464584375) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13558735141384088070909321919861 : Int) * 13746662871631190957228032 + (665872191319348464584375 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (-12706418736495322036241321919861 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.hi)) = N3.frac (-12706418736495322036241321919861) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1353517575052917263480913920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-793991289853 : Int) * 1353517575052917263480913920000 ≤ (-977416825893828913530951222551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795497892032165523355204583424 rfl
  have hInt80 : (-977416825893828913530951222551 : Int) * 1099511627776 < ((-793991289853 : Int)+1) * 1353517575052917263480913920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558019683020751740125709336575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.lo))) = N3.frac (-793991289853) 1099511627776 := root129_rdn_cert (-793991289853 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-793991289844 : Int)-1) * 17595728475687924425251880960000 < (-12706418736495322036241321919861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6414088619602523582399317540863 rfl
  have hInt84 : (-12706418736495322036241321919861 : Int) * 1099511627776 ≤ (-793991289844 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11181639856085400842852563419136 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.hi))) = N3.frac (-793991289844) 1099511627776 := root129_rup_cert (-793991289844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082E2.g.lo = N3.frac (-793991289853) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-793991289853 : Int) * 1099511627776 = (-793991289853 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.lo))) = q11EdgeS000G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082E2.g.hi = N3.frac (-198497822461) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-793991289844 : Int) * 274877906944 = (-198497822461 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E2AtanValue.hi))) = q11EdgeS000G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082E2.l.lo = N3.frac (-1975803216995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1975803216995 : Int) * 2199023255552 = (-1975803216995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.lo) = q11EdgeS000G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082E2.l.hi = N3.frac (-1975803216957) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1975803216957 : Int) * 2199023255552 = (-1975803216957 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E2LogValue.hi) = q11EdgeS000G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082E2.a.lo = N3.frac (1639285398891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639285398891 : Int) * 1099511627776 = (1639285398891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082E2AtanValue.lo = q11EdgeS000G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082E2.a.hi = N3.frac (1639285398893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639285398893 : Int) * 1099511627776 = (1639285398893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082E2AtanValue.hi = q11EdgeS000G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082E2_exact : edge (q11EdgeS000G018082X - 2) q11EdgeS000G018082Y = q11EdgeS000G018082E2 := by
  rw [q11EdgeS000G018082E2U_exact]
  exact q11EdgeS000G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
