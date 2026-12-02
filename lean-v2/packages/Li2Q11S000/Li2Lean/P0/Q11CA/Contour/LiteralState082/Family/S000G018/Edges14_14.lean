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
def q11EdgeS000G018082E0U : Rat := ((19250958041132261929 : Rat) / 8001610911236605000)
def q11EdgeS000G018082E0LogArgument : Rat := ((370666967738361937616218935395862801041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082E0AtanArgument : Rat := ((19250958041132261929 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082E0U_exact : q11EdgeS000G018082X = q11EdgeS000G018082E0U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082E0U = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19250958041132261929 : Int) * 8001610911236605000 = (19250958041132261929 : Int) * 8001610911236605000 := rfl
  have hBridge6 : q11EdgeS000G018082X = q11EdgeS000G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G018082E0LogArgument_exact : q11EdgeS000G018082E0U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082E0LogArgument := by
  have hBridge1 : q11EdgeS000G018082E0U = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19250958041132261929 : Int) * (19250958041132261929 : Int) * (64025777174820692220250291926025000000 : Int) = (370599385501434895372218935395862801041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082E0U * q11EdgeS000G018082E0U) = N3.frac (370599385501434895372218935395862801041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0U ^ 2) = (q11EdgeS000G018082E0U * q11EdgeS000G018082E0U) := pow_two q11EdgeS000G018082E0U
  have hBridge8 : (q11EdgeS000G018082E0U ^ 2) = N3.frac (370599385501434895372218935395862801041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((370599385501434895372218935395862801041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082E0U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082E0LogArgument = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 = (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082E0U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082E0AtanArgument_exact : q11EdgeS000G018082E0U / q11EdgeS000G018082Y = q11EdgeS000G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G018082E0U = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19250958041132261929 : Int) * 1600322182247321 * (259965838000000000 : Int) = (19250958041132261929 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082E0U / q11EdgeS000G018082Y) = N3.frac (19250958041132261929) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082E0AtanArgument = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19250958041132261929 : Int) * 259965838000000000 = (19250958041132261929 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082E0U / q11EdgeS000G018082Y) = q11EdgeS000G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082E0LogK : Int := 3
def q11EdgeS000G018082E0LogDown : Rat := ((99460097129 : Rat) / 137438953472)
def q11EdgeS000G018082E0LogUp : Rat := ((795680777033 : Rat) / 1099511627776)
def q11EdgeS000G018082E0LogY : Rat := ((-37978856343 : Rat) / 236899050601)
theorem q11EdgeS000G018082E0LogK_exact : logRed q11EdgeS000G018082E0LogArgument = q11EdgeS000G018082E0LogK := by
  have hBridge1 : q11EdgeS000G018082E0LogArgument = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1618988256431370460606902631565423439 : Int) * 370666967738361937616218935395862801041 + (9372872838026807869069605408752842471 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082E0LogArgument.num = (370666967738361937616218935395862801041 : Int) ∧ q11EdgeS000G018082E0LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (-1618988256431370460606902631565423439) (9372872838026807869069605408752842471) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 370666967738361937616218935395862801041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (370666967738361937616218935395862801041 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 370666967738361937616218935395862801041 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (370666967738361937616218935395862801041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082E0LogArgument / pow2z (3 : Int)) = N3.frac (370666967738361937616218935395862801041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (370666967738361937616218935395862801041 : Int) * 3 ≤ (4 : Int) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936823966379176338199352535445211596877 rfl
  have hBridge42 : (q11EdgeS000G018082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (512206217398565537762002335408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512206217398565537762002335408199999999 rfl
  have hInt45 : (2 : Int) * 512206217398565537762002335408200000000 ≤ (370666967738361937616218935395862801041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87588468417954737324652135371188403123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 370666967738361937616218935395862801041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G018082E0LogDown_exact : rdn (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK) = q11EdgeS000G018082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogArgument = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512206217398565537762002335408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370666967738361937616218935395862801041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK) = N3.frac (370666967738361937616218935395862801041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512206217398565537762002335408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795680777032 : Int) * 512206217398565537762002335408200000000 ≤ (370666967738361937616218935395862801041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488266579603290313703628404094337314816 rfl
  have hInt18 : (370666967738361937616218935395862801041 : Int) * 1099511627776 < ((795680777032 : Int)+1) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23939637795275224058373931313862685183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK)) = N3.frac (795680777032) 1099511627776 := root129_rdn_cert (795680777032 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082E0LogDown = N3.frac (99460097129) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795680777032 : Int) * 137438953472 = (99460097129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK)) = q11EdgeS000G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082E0LogUp_exact : rup (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK) = q11EdgeS000G018082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogArgument = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (512206217398565537762002335408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370666967738361937616218935395862801041 : Int) * 1 * (512206217398565537762002335408200000000 : Int) = (370666967738361937616218935395862801041 : Int) * 64025777174820692220250291926025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK) = N3.frac (370666967738361937616218935395862801041) (512206217398565537762002335408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (512206217398565537762002335408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795680777033 : Int)-1) * 512206217398565537762002335408200000000 < (370666967738361937616218935395862801041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488266579603290313703628404094337314815 rfl
  have hInt18 : (370666967738361937616218935395862801041 : Int) * 1099511627776 ≤ (795680777033 : Int) * 512206217398565537762002335408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23939637795275224058373931313862685184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK)) = N3.frac (795680777033) 1099511627776 := root129_rup_cert (795680777033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082E0LogUp = N3.frac (795680777033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795680777033 : Int) * 1099511627776 = (795680777033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082E0LogArgument / pow2z q11EdgeS000G018082E0LogK)) = q11EdgeS000G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082E0LogY_exact : logCoordinate q11EdgeS000G018082E0LogDown = q11EdgeS000G018082E0LogY := by
  have hBridge1 : q11EdgeS000G018082E0LogDown = N3.frac (99460097129) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((99460097129 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37978856343 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082E0LogDown - (1 : Rat)) = N3.frac (-37978856343) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((99460097129 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (236899050601 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082E0LogDown + (1 : Rat)) = N3.frac (236899050601) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37978856343 : Int) * 137438953472 * (236899050601 : Int) = (-37978856343 : Int) * 137438953472 * (236899050601 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082E0LogDown - (1 : Rat)) / (q11EdgeS000G018082E0LogDown + (1 : Rat))) = N3.frac (-37978856343) (236899050601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082E0LogDown = ((q11EdgeS000G018082E0LogDown - (1 : Rat)) / (q11EdgeS000G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082E0LogDown = N3.frac (-37978856343) (236899050601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt23 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37978856343 : Int) * 236899050601 = (-37978856343 : Int) * 236899050601 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082E0LogDown = q11EdgeS000G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082E0LogH0 : Rat := ((216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692 : Rat) / 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385)
def q11EdgeS000G018082E0LogH1 : Rat := ((3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929 : Rat) / 11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155)
def q11EdgeS000G018082E0LogH2 : Rat := ((13865353896354319160193884678944425429483607570008574725532103220409952 : Rat) / 68051962022498734263300854983434060345196327493474334507685096085886385)
def q11EdgeS000G018082E0LogH3 : Rat := ((35352556248602853658930080554905532278077288215 : Rat) / 242518015698538775311082498866921761191121904877)
def q11EdgeS000G018082E0LogH4 : Rat := ((630314303694306825076052 : Rat) / 5555994857389860687658899)
def q11EdgeS000G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082E0LogP1 : Rat := ((1442393529122231333649 : Rat) / 56121160175655158461201)
def q11EdgeS000G018082E0LogP2 : Rat := ((2080499092853685210407655613567613159655201 : Rat) / 3149584619461542536507564920349633262222362401)
def q11EdgeS000G018082E0LogP3 : Rat := ((3000898428876827870070046537563004746067776528932706979229158449 : Rat) / 176758342915581127956625597359568987909600850632400868851130119703601)
def q11EdgeS000G018082E0LogP4 : Rat := ((4328476475365007074942691346221007354858269905226198736968820363600186700209206350401 : Rat) / 9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801)
def q11EdgeS000G018082E0LogP5 : Rat := ((6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249 : Rat) / 556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001)
def q11EdgeS000G018082E0LogP6 : Rat := ((9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601 : Rat) / 31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201)
theorem q11EdgeS000G018082E0LogH6_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 6 0 = q11EdgeS000G018082E0LogH6 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082E0LogH5_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 5 1 = q11EdgeS000G018082E0LogH5 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56121160175655158461201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH6)) = q11EdgeS000G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 5 0 q11EdgeS000G018082E0LogH6 q11EdgeS000G018082E0LogH5 q11EdgeS000G018082E0LogH6_exact hBridge32
theorem q11EdgeS000G018082E0LogH4_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 4 2 = q11EdgeS000G018082E0LogH4 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH4 = N3.frac (630314303694306825076052) (5555994857389860687658899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (617332761932206743073211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (1 : Int) * (617332761932206743073211 : Int) = (1442393529122231333649 : Int) * 56121160175655158461201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH5) = N3.frac (1442393529122231333649) (617332761932206743073211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (617332761932206743073211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5555994857389860687658899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 617332761932206743073211 + (1442393529122231333649 : Int) * 9) * (5555994857389860687658899 : Int) = (630314303694306825076052 : Int) * 9 * 617332761932206743073211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH5)) = N3.frac (630314303694306825076052) (5555994857389860687658899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5555994857389860687658899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5555994857389860687658899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (630314303694306825076052 : Int) * 5555994857389860687658899 = (630314303694306825076052 : Int) * 5555994857389860687658899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH5)) = q11EdgeS000G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 4 1 q11EdgeS000G018082E0LogH5 q11EdgeS000G018082E0LogH4 q11EdgeS000G018082E0LogH5_exact hBridge32
theorem q11EdgeS000G018082E0LogH3_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 3 3 = q11EdgeS000G018082E0LogH3 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH3 = N3.frac (35352556248602853658930080554905532278077288215) (242518015698538775311082498866921761191121904877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH4 = N3.frac (630314303694306825076052) (5555994857389860687658899) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5555994857389860687658899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34645430814076967901583214123845965884445986411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (630314303694306825076052 : Int) * (34645430814076967901583214123845965884445986411 : Int) = (101017919217983679620980918722795199090185972 : Int) * 56121160175655158461201 * 5555994857389860687658899 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH4) = N3.frac (101017919217983679620980918722795199090185972) (34645430814076967901583214123845965884445986411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34645430814076967901583214123845965884445986411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242518015698538775311082498866921761191121904877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34645430814076967901583214123845965884445986411 + (101017919217983679620980918722795199090185972 : Int) * 7) * (242518015698538775311082498866921761191121904877 : Int) = (35352556248602853658930080554905532278077288215 : Int) * 7 * 34645430814076967901583214123845965884445986411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH4)) = N3.frac (35352556248602853658930080554905532278077288215) (242518015698538775311082498866921761191121904877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242518015698538775311082498866921761191121904877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242518015698538775311082498866921761191121904877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35352556248602853658930080554905532278077288215 : Int) * 242518015698538775311082498866921761191121904877 = (35352556248602853658930080554905532278077288215 : Int) * 242518015698538775311082498866921761191121904877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH4)) = q11EdgeS000G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 3 2 q11EdgeS000G018082E0LogH4 q11EdgeS000G018082E0LogH3 q11EdgeS000G018082E0LogH4_exact hBridge32
theorem q11EdgeS000G018082E0LogH2_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 2 4 = q11EdgeS000G018082E0LogH2 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH2 = N3.frac (13865353896354319160193884678944425429483607570008574725532103220409952) (68051962022498734263300854983434060345196327493474334507685096085886385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH3 = N3.frac (35352556248602853658930080554905532278077288215) (242518015698538775311082498866921761191121904877) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242518015698538775311082498866921761191121904877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13610392404499746852660170996686812069039265498694866901537019217177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (35352556248602853658930080554905532278077288215 : Int) * (13610392404499746852660170996686812069039265498694866901537019217177277 : Int) = (50992298370914461506742736451522672088868414262741564799016800646535 : Int) * 56121160175655158461201 * 242518015698538775311082498866921761191121904877 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH3) = N3.frac (50992298370914461506742736451522672088868414262741564799016800646535) (13610392404499746852660170996686812069039265498694866901537019217177277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13610392404499746852660170996686812069039265498694866901537019217177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68051962022498734263300854983434060345196327493474334507685096085886385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13610392404499746852660170996686812069039265498694866901537019217177277 + (50992298370914461506742736451522672088868414262741564799016800646535 : Int) * 5) * (68051962022498734263300854983434060345196327493474334507685096085886385 : Int) = (13865353896354319160193884678944425429483607570008574725532103220409952 : Int) * 5 * 13610392404499746852660170996686812069039265498694866901537019217177277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH3)) = N3.frac (13865353896354319160193884678944425429483607570008574725532103220409952) (68051962022498734263300854983434060345196327493474334507685096085886385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68051962022498734263300854983434060345196327493474334507685096085886385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68051962022498734263300854983434060345196327493474334507685096085886385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13865353896354319160193884678944425429483607570008574725532103220409952 : Int) * 68051962022498734263300854983434060345196327493474334507685096085886385 = (13865353896354319160193884678944425429483607570008574725532103220409952 : Int) * 68051962022498734263300854983434060345196327493474334507685096085886385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH3)) = q11EdgeS000G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 2 3 q11EdgeS000G018082E0LogH3 q11EdgeS000G018082E0LogH2 q11EdgeS000G018082E0LogH3_exact hBridge32
theorem q11EdgeS000G018082E0LogH1_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 1 5 = q11EdgeS000G018082E0LogH1 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH1 = N3.frac (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929) (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH2 = N3.frac (13865353896354319160193884678944425429483607570008574725532103220409952) (68051962022498734263300854983434060345196327493474334507685096085886385) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68051962022498734263300854983434060345196327493474334507685096085886385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (13865353896354319160193884678944425429483607570008574725532103220409952 : Int) * (3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385 : Int) = (19999296739091187346131120596273573987831686680355593617286356989946838599795244229472074848 : Int) * 56121160175655158461201 * 68051962022498734263300854983434060345196327493474334507685096085886385 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH2) = N3.frac (19999296739091187346131120596273573987831686680355593617286356989946838599795244229472074848) (3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385 + (19999296739091187346131120596273573987831686680355593617286356989946838599795244229472074848 : Int) * 3) * (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 : Int) = (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929 : Int) * 3 * 3819155060932253238045837069220664274701233198405439594950186140261537870897028527130716648385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH2)) = N3.frac (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929) (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929 : Int) * 11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 = (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929 : Int) * 11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH2)) = q11EdgeS000G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 1 4 q11EdgeS000G018082E0LogH2 q11EdgeS000G018082E0LogH1 q11EdgeS000G018082E0LogH2_exact hBridge32
theorem q11EdgeS000G018082E0LogH0_exact : hsum (q11EdgeS000G018082E0LogY ^ 2) 0 6 = q11EdgeS000G018082E0LogH0 := by
  have hBridge1 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt2 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge6 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge8 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082E0LogH0 = N3.frac (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692) (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082E0LogH1 = N3.frac (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929) (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155) := rfl
  have hInt19 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1442393529122231333649 : Int) * (3879152951149526800084230431009484996664728258446506375802045211231378386696414259819132872929 : Int) * (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) = (1865088371737828202167010479007508329309303353012555480354068606961547958303990969862966240189280893675282839629307 : Int) * 56121160175655158461201 * 11457465182796759714137511207661992824103699595216318784850558420784613612691085581392149945155 := rfl
  have hBridge23 : ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH1) = N3.frac (1865088371737828202167010479007508329309303353012555480354068606961547958303990969862966240189280893675282839629307) (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 + (1865088371737828202167010479007508329309303353012555480354068606961547958303990969862966240189280893675282839629307 : Int) * 1) * (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) = (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692 : Int) * 1 * 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH1)) = N3.frac (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692) (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692 : Int) * 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 = (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692 : Int) * 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082E0LogY ^ 2) * q11EdgeS000G018082E0LogH1)) = q11EdgeS000G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 0 5 q11EdgeS000G018082E0LogH1 q11EdgeS000G018082E0LogH0 q11EdgeS000G018082E0LogH1_exact hBridge32
theorem q11EdgeS000G018082E0LogP0_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082E0LogP0 := by
  have hBridge1 : q11EdgeS000G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082E0LogP1_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082E0LogP1 := by
  have hBridge1 : q11EdgeS000G018082E0LogP1 = N3.frac (1442393529122231333649) (56121160175655158461201) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1442393529122231333649 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 1 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP0 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1442393529122231333649 : Int) * 56121160175655158461201 = (1442393529122231333649 : Int) * 56121160175655158461201 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP0 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 0 q11EdgeS000G018082E0LogP0 q11EdgeS000G018082E0LogP1 q11EdgeS000G018082E0LogP0_exact hBridge19
theorem q11EdgeS000G018082E0LogP2_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082E0LogP2 := by
  have hBridge1 : q11EdgeS000G018082E0LogP2 = N3.frac (2080499092853685210407655613567613159655201) (3149584619461542536507564920349633262222362401) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP1 = N3.frac (1442393529122231333649) (56121160175655158461201) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3149584619461542536507564920349633262222362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1442393529122231333649 : Int) * (1442393529122231333649 : Int) * (3149584619461542536507564920349633262222362401 : Int) = (2080499092853685210407655613567613159655201 : Int) * 56121160175655158461201 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP1 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (2080499092853685210407655613567613159655201) (3149584619461542536507564920349633262222362401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3149584619461542536507564920349633262222362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3149584619461542536507564920349633262222362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2080499092853685210407655613567613159655201 : Int) * 3149584619461542536507564920349633262222362401 = (2080499092853685210407655613567613159655201 : Int) * 3149584619461542536507564920349633262222362401 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP1 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 1 q11EdgeS000G018082E0LogP1 q11EdgeS000G018082E0LogP2 q11EdgeS000G018082E0LogP1_exact hBridge19
theorem q11EdgeS000G018082E0LogP3_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082E0LogP3 := by
  have hBridge1 : q11EdgeS000G018082E0LogP3 = N3.frac (3000898428876827870070046537563004746067776528932706979229158449) (176758342915581127956625597359568987909600850632400868851130119703601) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP2 = N3.frac (2080499092853685210407655613567613159655201) (3149584619461542536507564920349633262222362401) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (3149584619461542536507564920349633262222362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176758342915581127956625597359568987909600850632400868851130119703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2080499092853685210407655613567613159655201 : Int) * (1442393529122231333649 : Int) * (176758342915581127956625597359568987909600850632400868851130119703601 : Int) = (3000898428876827870070046537563004746067776528932706979229158449 : Int) * 3149584619461542536507564920349633262222362401 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP2 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (3000898428876827870070046537563004746067776528932706979229158449) (176758342915581127956625597359568987909600850632400868851130119703601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176758342915581127956625597359568987909600850632400868851130119703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176758342915581127956625597359568987909600850632400868851130119703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3000898428876827870070046537563004746067776528932706979229158449 : Int) * 176758342915581127956625597359568987909600850632400868851130119703601 = (3000898428876827870070046537563004746067776528932706979229158449 : Int) * 176758342915581127956625597359568987909600850632400868851130119703601 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP2 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 2 q11EdgeS000G018082E0LogP2 q11EdgeS000G018082E0LogP3 q11EdgeS000G018082E0LogP2_exact hBridge19
theorem q11EdgeS000G018082E0LogP4_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082E0LogP4 := by
  have hBridge1 : q11EdgeS000G018082E0LogP4 = N3.frac (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401) (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP3 = N3.frac (3000898428876827870070046537563004746067776528932706979229158449) (176758342915581127956625597359568987909600850632400868851130119703601) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (176758342915581127956625597359568987909600850632400868851130119703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3000898428876827870070046537563004746067776528932706979229158449 : Int) * (1442393529122231333649 : Int) * (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 : Int) = (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401 : Int) * 176758342915581127956625597359568987909600850632400868851130119703601 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP3 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401) (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401 : Int) * 9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 = (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401 : Int) * 9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP3 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 3 q11EdgeS000G018082E0LogP3 q11EdgeS000G018082E0LogP4 q11EdgeS000G018082E0LogP3_exact hBridge19
theorem q11EdgeS000G018082E0LogP5_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082E0LogP5 := by
  have hBridge1 : q11EdgeS000G018082E0LogP5 = N3.frac (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249) (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP4 = N3.frac (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401) (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4328476475365007074942691346221007354858269905226198736968820363600186700209206350401 : Int) * (1442393529122231333649 : Int) * (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 : Int) = (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249 : Int) * 9919883275148709709209966413560166947275930385468674272597886078601397067265009161378484801 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP4 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249) (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249 : Int) * 556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 = (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249 : Int) * 556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP4 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 4 q11EdgeS000G018082E0LogP4 q11EdgeS000G018082E0LogP5 q11EdgeS000G018082E0LogP4_exact hBridge19
theorem q11EdgeS000G018082E0LogP6_exact : (q11EdgeS000G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082E0LogP6 := by
  have hBridge1 : q11EdgeS000G018082E0LogP6 = N3.frac (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601) (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201) := rfl
  have hBridge2 : q11EdgeS000G018082E0LogP5 = N3.frac (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249) (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001) := rfl
  have hBridge3 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hInt4 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge8 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge10 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge9.trans hBridge8
  have hInt11 : (556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6243366459024289570188743752470045266002940148718276469364398673854754712346782101436072794646354235943249 : Int) * (1442393529122231333649 : Int) * (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 : Int) = (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601 : Int) * 556715358208423429996990162539307071020734240842242921547456833391216373834656819755402507007563895757172126706001 * 56121160175655158461201 := rfl
  have hBridge15 : (q11EdgeS000G018082E0LogP5 * (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601) (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601 : Int) * 31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 = (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601 : Int) * 31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 := rfl
  have hBridge19 : (q11EdgeS000G018082E0LogP5 * (q11EdgeS000G018082E0LogY ^ 2)) = q11EdgeS000G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0LogY ^ 2) 5 q11EdgeS000G018082E0LogP5 q11EdgeS000G018082E0LogP6 q11EdgeS000G018082E0LogP5_exact hBridge19
def q11EdgeS000G018082E0LogPositive : QI := ⟨((965381229955 : Rat) / 549755813888), ((1930762460121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082E0LogPositive_exact : logPos q11EdgeS000G018082E0LogArgument q11EdgeS000G018082E0LogK = q11EdgeS000G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082E0LogArgument q11EdgeS000G018082E0LogK q11EdgeS000G018082E0LogDown q11EdgeS000G018082E0LogUp q11EdgeS000G018082E0LogY q11EdgeS000G018082E0LogH0 q11EdgeS000G018082E0LogP6 q11EdgeS000G018082E0LogPositive
    q11EdgeS000G018082E0LogDown_exact q11EdgeS000G018082E0LogUp_exact q11EdgeS000G018082E0LogY_exact q11EdgeS000G018082E0LogH0_exact q11EdgeS000G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0LogDown = N3.frac (99460097129) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G018082E0LogUp = N3.frac (795680777033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082E0LogY = N3.frac (-37978856343) (236899050601) := rfl
  have hBridge7 : q11EdgeS000G018082E0LogH0 = N3.frac (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692) (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385) := rfl
  have hBridge8 : q11EdgeS000G018082E0LogP6 = N3.frac (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601) (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (99460097129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99460097128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (236899050601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236899050600 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37978856343 : Int) * 1 < (0 : Int) * 236899050601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37978856342 rfl
  have hBridge16 : q11EdgeS000G018082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082E0LogY) = N3.frac (37978856343) (236899050601) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37978856343) (236899050601))
  have hInt18 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37978856343 : Int) * (216200501281980848751008223056640730672291986077276080276124949462579851884646866575692931438101380760186551621439692 : Int) * (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) = (-8211047779472937989191752279879858662365531149779024349557085228357455248893221152963330178768200736561069177911211781306166356 : Int) * 236899050601 * 214335412910243020548841212577633222342982682724263524795770880855618303926342875605829965197912099866511268781810385 := rfl
  have hBridge22 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0) = N3.frac (-8211047779472937989191752279879858662365531149779024349557085228357455248893221152963330178768200736561069177911211781306166356) (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8211047779472937989191752279879858662365531149779024349557085228357455248893221152963330178768200736561069177911211781306166356 : Int) * (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) = (-16422095558945875978383504559759717324731062299558048699114170456714910497786442305926660357536401473122138355822423562612332712 : Int) * 1 * 50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) = N3.frac (-16422095558945875978383504559759717324731062299558048699114170456714910497786442305926660357536401473122138355822423562612332712) (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7401558280554257702953506591276576975827114770341386036288756203182578462838019858083430824259999066844015256457974294369364692205132796635571737801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37978856343 : Int) * (9005391380435413938608408922650902199532054936272477957377136720975385224237448563294327549002981169172951954410744736748085601 : Int) * (7401558280554257702953506591276576975827114770341386036288756203182578462838019858083430824259999066844015256457974294369364692205132796635571737801 : Int) = (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 236899050601 * 31243511790262169126494778878400799285215514371741304572020158609325208938717015901560197339002923254032713009124830918002167212092367201 := rfl
  have hBridge32 : ((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) = N3.frac (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143) (7401558280554257702953506591276576975827114770341386036288756203182578462838019858083430824259999066844015256457974294369364692205132796635571737801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (236899050601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37978856343 : Int) * (-37978856343 : Int) * (56121160175655158461201 : Int) = (1442393529122231333649 : Int) * 236899050601 * 236899050601 := rfl
  have hBridge37 : (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) = N3.frac (1442393529122231333649) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082E0LogY ^ 2) = (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogY) := pow_two q11EdgeS000G018082E0LogY
  have hBridge39 : (q11EdgeS000G018082E0LogY ^ 2) = N3.frac (1442393529122231333649) (56121160175655158461201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56121160175655158461201 - (1442393529122231333649 : Int) * 1) * (56121160175655158461201 : Int) = (54678766646532927127552 : Int) * 1 * 56121160175655158461201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2)) = N3.frac (54678766646532927127552) (56121160175655158461201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7401558280554257702953506591276576975827114770341386036288756203182578462838019858083430824259999066844015256457974294369364692205132796635571737801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56121160175655158461201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7211327719819633705626152895191959204613976984866561180062554710774929092147375725191980383480956837987048640809288276451335224314099359990260170752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54678766646532927127552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 56121160175655158461201 * (7211327719819633705626152895191959204613976984866561180062554710774929092147375725191980383480956837987048640809288276451335224314099359990260170752 : Int) = (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 7401558280554257702953506591276576975827114770341386036288756203182578462838019858083430824259999066844015256457974294369364692205132796635571737801 * (54678766646532927127552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))) = N3.frac (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143) (7211327719819633705626152895191959204613976984866561180062554710774929092147375725191980383480956837987048640809288276451335224314099359990260170752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7211327719819633705626152895191959204613976984866561180062554710774929092147375725191980383480956837987048640809288276451335224314099359990260170752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * (3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 : Int) = (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 1 * 7211327719819633705626152895191959204613976984866561180062554710774929092147375725191980383480956837987048640809288276451335224314099359990260170752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2)))) = N3.frac (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143) (3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G018082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G018082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795680777033 : Int) * 137438953472 - (99460097129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795680777032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (99460097129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (795680777032 : Int) = (1 : Int) * 1099511627776 * (99460097129 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) / q11EdgeS000G018082E0LogDown) = N3.frac (1) (795680777032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16422095558945875978383504559759717324731062299558048699114170456714910497786442305926660357536401473122138355822423562612332712 : Int) * 3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 - (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385) * (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) = (-448969965589008704527119146854684656844578335482723249351676749178867675773277256449133628588019043356660147144005211083895641837937773390716782640567 : Int) * 50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 * 3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) = N3.frac (-448969965589008704527119146854684656844578335482723249351676749178867675773277256449133628588019043356660147144005211083895641837937773390716782640567) (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-448969965589008704527119146854684656844578335482723249351676749178867675773277256449133628588019043356660147144005211083895641837937773390716782640567 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) * (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Int) = (232474366419658111438324353307416259325809267246752720080744716088625348792761322373434638095631306743051919058183648898659288644563228218575575485819718065197905401 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogK : Rat) * L2.lo)) = N3.frac (232474366419658111438324353307416259325809267246752720080744716088625348792761322373434638095631306743051919058183648898659288644563228218575575485819718065197905401) (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16422095558945875978383504559759717324731062299558048699114170456714910497786442305926660357536401473122138355822423562612332712 : Int) * 3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 + (342014465550047046764148583805158013375370636248276460247860352598594230270398900706207008810371514702753722397806759572598896020645817143 : Int) * 50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385) * (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) = (-448969965325657566053582920846290247314606665183687859440503874788015204272359699140926475044239646572674080822884844837584436967036623454819503440457 : Int) * 50775855828609889996207017210342930380648938331962033291051944094617462756988497865021361456022247525826818408478810024502291385 * 3605663859909816852813076447595979602306988492433280590031277355387464546073687862595990191740478418993524320404644138225667612157049679995130085376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) = N3.frac (-448969965325657566053582920846290247314606665183687859440503874788015204272359699140926475044239646572674080822884844837584436967036623454819503440457) (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795680777032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-448969965325657566053582920846290247314606665183687859440503874788015204272359699140926475044239646572674080822884844837584436967036623454819503440457 : Int) * 795680777032 + (1 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) * (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) = (-448969965323912920931900597176883313690893608872250323269360692992025353477770880483552366294012186014313996859910100034191258901722749053414403080777 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 * 795680777032 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) / q11EdgeS000G018082E0LogDown)) = N3.frac (-448969965323912920931900597176883313690893608872250323269360692992025353477770880483552366294012186014313996859910100034191258901722749053414403080777) (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-448969965323912920931900597176883313690893608872250323269360692992025353477770880483552366294012186014313996859910100034191258901722749053414403080777 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760) * (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Int) = (232474366444939615458956438290860204411209260180736168349919351775080385087411638736869790516125573903815136884603037061619522669210215019432454305460010459873577479 : Int) * 1388180586065279488333034432324452146888190569586813027162041781824173850238369827099456223820084191312506863355787993216882030680464126798125082869760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) / q11EdgeS000G018082E0LogDown)) + ((q11EdgeS000G018082E0LogK : Rat) * L2.hi)) = N3.frac (232474366444939615458956438290860204411209260180736168349919351775080385087411638736869790516125573903815136884603037061619522669210215019432454305460010459873577479) (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930762459910 : Int) * 132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 ≤ (232474366419658111438324353307416259325809267246752720080744716088625348792761322373434638095631306743051919058183648898659288644563228218575575485819718065197905401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4999152185838650019557696184972925122568579663457706853101911604616443400215032928815663804184984625697856825610794799973874467767156856740055543142263039172018176 rfl
  have hInt115 : (232474366419658111438324353307416259325809267246752720080744716088625348792761322373434638095631306743051919058183648898659288644563228218575575485819718065197905401 : Int) * 1099511627776 < ((1930762459910 : Int)+1) * 132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127388064960584641027827942273703617816444955796710466666227329368300526875508407918529328244086594288229875962073454431067273782856939708327720456857736960827981823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogK : Rat) * L2.lo))) = N3.frac (1930762459910) 1099511627776 := root129_rdn_cert (1930762459910 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930762460121 : Int)-1) * 132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 < (232474366444939615458956438290860204411209260180736168349919351775080385087411638736869790516125573903815136884603037061619522669210215019432454305460010459873577479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991189787619978627791691162200470832765447309834755419917418656181590972245699862685442074140923534916068114311719478840903020440460781982505209583505107744456703 rfl
  have hInt119 : (232474366444939615458956438290860204411209260180736168349919351775080385087411638736869790516125573903815136884603037061619522669210215019432454305460010459873577479 : Int) * 1099511627776 ≤ (1930762460121 : Int) * 132387217146423291047385638458676542939013535460168173519329240972916970275723440847344992048271578913927732787684249231041148250624096565067776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131396027358803312419593947296476072106248088150333418099411822316735379303477740984659549974130655379011664673372529752200245230183635783085270790416494892255543296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) / q11EdgeS000G018082E0LogDown)) + ((q11EdgeS000G018082E0LogK : Rat) * L2.hi))) = N3.frac (1930762460121) 1099511627776 := root129_rup_cert (1930762460121 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082E0LogPositive.lo = N3.frac (965381229955) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G018082E0LogPositive.hi = N3.frac (1930762460121) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930762459910 : Int) * 549755813888 = (965381229955 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogK : Rat) * L2.lo))) = q11EdgeS000G018082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930762460121 : Int) * 1099511627776 = (1930762460121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082E0LogY * q11EdgeS000G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082E0LogY) * q11EdgeS000G018082E0LogP6) / ((1 : Rat) - (q11EdgeS000G018082E0LogY ^ 2))))) + ((q11EdgeS000G018082E0LogUp - q11EdgeS000G018082E0LogDown) / q11EdgeS000G018082E0LogDown)) + ((q11EdgeS000G018082E0LogK : Rat) * L2.hi))) = q11EdgeS000G018082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082E0LogValue : QI := ⟨((965381229955 : Rat) / 549755813888), ((1930762460121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082E0LogValue_exact : logI q11EdgeS000G018082E0LogArgument = q11EdgeS000G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082E0LogArgument q11EdgeS000G018082E0LogK q11EdgeS000G018082E0LogPositive q11EdgeS000G018082E0LogValue q11EdgeS000G018082E0LogK_exact q11EdgeS000G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0LogArgument = N3.frac (370666967738361937616218935395862801041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (370666967738361937616218935395862801041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370666967738361937616218935395862801040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082E0LogPositive.lo = N3.frac (965381229955) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G018082E0LogPositive.hi = N3.frac (1930762460121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082E0LogValue.lo = N3.frac (965381229955) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G018082E0LogValue.hi = N3.frac (1930762460121) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965381229955 : Int) * 549755813888 = (965381229955 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G018082E0LogPositive.lo = q11EdgeS000G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930762460121 : Int) * 1099511627776 = (1930762460121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082E0LogPositive.hi = q11EdgeS000G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082E0AtanMagnitude : Rat := ((19250958041132261929 : Rat) / 259965838000000000)
def q11EdgeS000G018082E0AtanReduced : Rat := ((259965838000000000 : Rat) / 19250958041132261929)
def q11EdgeS000G018082E0AtanRatio : Rat := ((259965838000000000 : Rat) / 19250958041132261929)
def q11EdgeS000G018082E0AtanDown : Rat := ((14847856459 : Rat) / 1099511627776)
def q11EdgeS000G018082E0AtanUp : Rat := ((3711964115 : Rat) / 274877906944)
def q11EdgeS000G018082E0AtanIndex : Nat := 0
theorem q11EdgeS000G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082E0AtanArgument = q11EdgeS000G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082E0AtanArgument = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (19250958041132261929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250958041132261929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082E0AtanMagnitude = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19250958041132261929 : Int) * 259965838000000000 = (19250958041132261929 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082E0AtanArgument = q11EdgeS000G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082E0AtanMagnitude = q11EdgeS000G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G018082E0AtanMagnitude = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (19250958041132261929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18990992203132261928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (19250958041132261929 : Int) = (259965838000000000 : Int) * 1 * (19250958041132261929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082E0AtanMagnitude) = N3.frac (259965838000000000) (19250958041132261929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082E0AtanReduced = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hInt14 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 19250958041132261929 = (259965838000000000 : Int) * 19250958041132261929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082E0AtanMagnitude) = q11EdgeS000G018082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082E0AtanIndex_exact : atIdx q11EdgeS000G018082E0AtanReduced = q11EdgeS000G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G018082E0AtanReduced = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19250958041132261929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19250958041132261928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 19250958041132261929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17171231337132261928 rfl
  have hBridge13 : q11EdgeS000G018082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082E0AtanIndex]
theorem q11EdgeS000G018082E0AtanRatio_exact : (q11EdgeS000G018082E0AtanReduced - (q11EdgeS000G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082E0AtanReduced * ((q11EdgeS000G018082E0AtanIndex : Rat) / 4)) = q11EdgeS000G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G018082E0AtanReduced = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 19250958041132261929) * (19250958041132261929 : Int) = (259965838000000000 : Int) * 19250958041132261929 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082E0AtanReduced - ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (19250958041132261929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19250958041132261929 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082E0AtanReduced * ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082E0AtanReduced * ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (19250958041132261929 : Int) = (259965838000000000 : Int) * 19250958041132261929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082E0AtanReduced - ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082E0AtanReduced * ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (19250958041132261929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082E0AtanRatio = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hInt35 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19250958041132261929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 19250958041132261929 = (259965838000000000 : Int) * 19250958041132261929 := rfl
  have hBridge38 : ((q11EdgeS000G018082E0AtanReduced - ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082E0AtanReduced * ((q11EdgeS000G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082E0AtanDown_exact : rdn q11EdgeS000G018082E0AtanRatio = q11EdgeS000G018082E0AtanDown := by
  have hBridge1 : q11EdgeS000G018082E0AtanRatio = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hInt2 : 0 < (19250958041132261929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14847856459 : Int) * 19250958041132261929 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12568273332217550589 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((14847856459 : Int)+1) * 19250958041132261929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6682684708914711339 rfl
  have hBridge5 : (rdn q11EdgeS000G018082E0AtanRatio) = N3.frac (14847856459) 1099511627776 := root129_rdn_cert (14847856459 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14847856459 : Int) * 1099511627776 = (14847856459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082E0AtanRatio) = q11EdgeS000G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082E0AtanUp_exact : rup q11EdgeS000G018082E0AtanRatio = q11EdgeS000G018082E0AtanUp := by
  have hBridge1 : q11EdgeS000G018082E0AtanRatio = N3.frac (259965838000000000) (19250958041132261929) := rfl
  have hInt2 : 0 < (19250958041132261929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14847856460 : Int)-1) * 19250958041132261929 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12568273332217550588 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (14847856460 : Int) * 19250958041132261929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6682684708914711340 rfl
  have hBridge5 : (rup q11EdgeS000G018082E0AtanRatio) = N3.frac (14847856460) 1099511627776 := root129_rup_cert (14847856460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082E0AtanUp = N3.frac (3711964115) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14847856460 : Int) * 274877906944 = (3711964115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082E0AtanRatio) = q11EdgeS000G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082E0AtanH0 : Rat := ((8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G018082E0AtanH1 : Rat := ((2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G018082E0AtanH2 : Rat := ((1224265549035167654513017799934793642265736416757236372045457353141892564493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G018082E0AtanH3 : Rat := ((144668143242003346741953282878416363638761751792655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G018082E0AtanH4 : Rat := ((13296199886188077309599807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082E0AtanP1 : Rat := ((220458841427068018681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082E0AtanP2 : Rat := ((48602100763365122035546310022114964979761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082E0AtanP3 : Rat := ((10714762825213092940524760607202685822758909904107231534915241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082E0AtanP4 : Rat := ((2362164198612296578093960168996178053512450231990277393792528139876055447139617121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082E0AtanP5 : Rat := ((520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082E0AtanP6 : Rat := ((114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082E0AtanH6_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 6 0 = q11EdgeS000G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082E0AtanH5_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 5 1 = q11EdgeS000G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-220458841427068018681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH6)) = q11EdgeS000G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 5 0 q11EdgeS000G018082E0AtanH6 q11EdgeS000G018082E0AtanH5 q11EdgeS000G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d997cb61ffe8240 : q11EdgeS000G018082E0AtanH4 = N3.frac (13296199886188077309599807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanH4_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 4 2 = q11EdgeS000G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH4 = N3.frac (13296199886188077309599807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d997cb61ffe8240
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-220458841427068018681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-220458841427068018681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH5) = N3.frac (-220458841427068018681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-220458841427068018681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296199886188077309599807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH5)) = N3.frac (13296199886188077309599807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296199886188077309599807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296199886188077309599807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH5)) = q11EdgeS000G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 4 1 q11EdgeS000G018082E0AtanH5 q11EdgeS000G018082E0AtanH4 q11EdgeS000G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e2528a816bfd92c : q11EdgeS000G018082E0AtanH3 = N3.frac (144668143242003346741953282878416363638761751792655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanH3_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 3 3 = q11EdgeS000G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH3 = N3.frac (144668143242003346741953282878416363638761751792655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e2528a816bfd92c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH4 = N3.frac (13296199886188077309599807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d997cb61ffe8240
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-220458841427068018681 : Int) * (13296199886188077309599807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2931264822291737173073651499379329596509994567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH4) = N3.frac (-2931264822291737173073651499379329596509994567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2931264822291737173073651499379329596509994567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668143242003346741953282878416363638761751792655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH4)) = N3.frac (144668143242003346741953282878416363638761751792655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668143242003346741953282878416363638761751792655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668143242003346741953282878416363638761751792655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH4)) = q11EdgeS000G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 3 2 q11EdgeS000G018082E0AtanH4 q11EdgeS000G018082E0AtanH3 q11EdgeS000G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb1e0a5dd0b7ea6e : q11EdgeS000G018082E0AtanH2 = N3.frac (1224265549035167654513017799934793642265736416757236372045457353141892564493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanH2_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 2 4 = q11EdgeS000G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH2 = N3.frac (1224265549035167654513017799934793642265736416757236372045457353141892564493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb1e0a5dd0b7ea6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH3 = N3.frac (144668143242003346741953282878416363638761751792655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e2528a816bfd92c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-220458841427068018681 : Int) * (144668143242003346741953282878416363638761751792655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31893371250537177641473616009777840541984755513513186563148870778588055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH3) = N3.frac (-31893371250537177641473616009777840541984755513513186563148870778588055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31893371250537177641473616009777840541984755513513186563148870778588055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224265549035167654513017799934793642265736416757236372045457353141892564493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH3)) = N3.frac (1224265549035167654513017799934793642265736416757236372045457353141892564493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224265549035167654513017799934793642265736416757236372045457353141892564493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224265549035167654513017799934793642265736416757236372045457353141892564493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH3)) = q11EdgeS000G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 2 3 q11EdgeS000G018082E0AtanH3 q11EdgeS000G018082E0AtanH2 q11EdgeS000G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3ddb09d732b70aa : q11EdgeS000G018082E0AtanH1 = N3.frac (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanH1_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 1 5 = q11EdgeS000G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH1 = N3.frac (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3ddb09d732b70aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH2 = N3.frac (1224265549035167654513017799934793642265736416757236372045457353141892564493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb1e0a5dd0b7ea6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-220458841427068018681 : Int) * (1224265549035167654513017799934793642265736416757236372045457353141892564493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-269900164539366391720484024989526921688310836246816860142087751767231390387435120389591521293733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH2) = N3.frac (-269900164539366391720484024989526921688310836246816860142087751767231390387435120389591521293733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-269900164539366391720484024989526921688310836246816860142087751767231390387435120389591521293733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH2)) = N3.frac (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH2)) = q11EdgeS000G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 1 4 q11EdgeS000G018082E0AtanH2 q11EdgeS000G018082E0AtanH1 q11EdgeS000G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7993e1b423cf3660 : q11EdgeS000G018082E0AtanH0 = N3.frac (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanH0_exact : hsum (-q11EdgeS000G018082E0AtanDown ^ 2) 0 6 = q11EdgeS000G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge8 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (-220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082E0AtanH0 = N3.frac (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7993e1b423cf3660
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082E0AtanH1 = N3.frac (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3ddb09d732b70aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-220458841427068018681 : Int) * (2466795126324111778774529586600843165444435412485687132428690969282896551886252400156131618890451547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-543826795587351580194266716980643954654087577206326830710778099152451490721823629766637521561002559551279160766721349507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH1) = N3.frac (-543826795587351580194266716980643954654087577206326830710778099152451490721823629766637521561002559551279160766721349507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-543826795587351580194266716980643954654087577206326830710778099152451490721823629766637521561002559551279160766721349507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH1)) = N3.frac (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082E0AtanDown ^ 2)) * q11EdgeS000G018082E0AtanH1)) = q11EdgeS000G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082E0AtanDown ^ 2) 0 5 q11EdgeS000G018082E0AtanH1 q11EdgeS000G018082E0AtanH0 q11EdgeS000G018082E0AtanH1_exact hBridge33
theorem q11EdgeS000G018082E0AtanP0_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bca0d7e30dcf77a : q11EdgeS000G018082E0AtanP1 = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP1_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP1 = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bca0d7e30dcf77a
  have hBridge2 : q11EdgeS000G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP0 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220458841427068018681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (220458841427068018681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP0 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 0 q11EdgeS000G018082E0AtanP0 q11EdgeS000G018082E0AtanP1 q11EdgeS000G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf9d62b6c904a884 : q11EdgeS000G018082E0AtanP2 = N3.frac (48602100763365122035546310022114964979761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP2_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP2 = N3.frac (48602100763365122035546310022114964979761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf9d62b6c904a884
  have hBridge2 : q11EdgeS000G018082E0AtanP1 = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bca0d7e30dcf77a
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220458841427068018681 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (48602100763365122035546310022114964979761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP1 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (48602100763365122035546310022114964979761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48602100763365122035546310022114964979761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (48602100763365122035546310022114964979761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP1 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 1 q11EdgeS000G018082E0AtanP1 q11EdgeS000G018082E0AtanP2 q11EdgeS000G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b39a36cfc4143350 : q11EdgeS000G018082E0AtanP3 = N3.frac (10714762825213092940524760607202685822758909904107231534915241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP3_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP3 = N3.frac (10714762825213092940524760607202685822758909904107231534915241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b39a36cfc4143350
  have hBridge2 : q11EdgeS000G018082E0AtanP2 = N3.frac (48602100763365122035546310022114964979761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf9d62b6c904a884
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48602100763365122035546310022114964979761 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10714762825213092940524760607202685822758909904107231534915241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP2 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (10714762825213092940524760607202685822758909904107231534915241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10714762825213092940524760607202685822758909904107231534915241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10714762825213092940524760607202685822758909904107231534915241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP2 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 2 q11EdgeS000G018082E0AtanP2 q11EdgeS000G018082E0AtanP3 q11EdgeS000G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba6eae2c9c1a6e9b : q11EdgeS000G018082E0AtanP4 = N3.frac (2362164198612296578093960168996178053512450231990277393792528139876055447139617121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP4_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP4 = N3.frac (2362164198612296578093960168996178053512450231990277393792528139876055447139617121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba6eae2c9c1a6e9b
  have hBridge2 : q11EdgeS000G018082E0AtanP3 = N3.frac (10714762825213092940524760607202685822758909904107231534915241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b39a36cfc4143350
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10714762825213092940524760607202685822758909904107231534915241 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2362164198612296578093960168996178053512450231990277393792528139876055447139617121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP3 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (2362164198612296578093960168996178053512450231990277393792528139876055447139617121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2362164198612296578093960168996178053512450231990277393792528139876055447139617121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2362164198612296578093960168996178053512450231990277393792528139876055447139617121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP3 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 3 q11EdgeS000G018082E0AtanP3 q11EdgeS000G018082E0AtanP4 q11EdgeS000G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9514311f3996eb1 : q11EdgeS000G018082E0AtanP5 = N3.frac (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP5_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP5 = N3.frac (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9514311f3996eb1
  have hBridge2 : q11EdgeS000G018082E0AtanP4 = N3.frac (2362164198612296578093960168996178053512450231990277393792528139876055447139617121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba6eae2c9c1a6e9b
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2362164198612296578093960168996178053512450231990277393792528139876055447139617121 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP4 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP4 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 4 q11EdgeS000G018082E0AtanP4 q11EdgeS000G018082E0AtanP5 q11EdgeS000G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_600d5aa48c47ff06 : q11EdgeS000G018082E0AtanP6 = N3.frac (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanP6_exact : (q11EdgeS000G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G018082E0AtanP6 = N3.frac (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_600d5aa48c47ff06
  have hBridge2 : q11EdgeS000G018082E0AtanP5 = N3.frac (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9514311f3996eb1
  have hBridge3 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14847856459 : Int) * (14847856459 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (220458841427068018681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082E0AtanDown ^ 2) = (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanDown) := pow_two q11EdgeS000G018082E0AtanDown
  have hBridge10 : (q11EdgeS000G018082E0AtanDown ^ 2) = N3.frac (220458841427068018681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (520759982486565496055406117246805303933120443189814990845707917999520468606942184403030573646415437401 : Int) * (220458841427068018681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082E0AtanP5 * (q11EdgeS000G018082E0AtanDown ^ 2)) = N3.frac (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082E0AtanP5 * (q11EdgeS000G018082E0AtanDown ^ 2)) = q11EdgeS000G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082E0AtanDown ^ 2) 5 q11EdgeS000G018082E0AtanP5 q11EdgeS000G018082E0AtanP6 q11EdgeS000G018082E0AtanP5_exact hBridge19
def q11EdgeS000G018082E0AtanSeries : QI := ⟨((2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Rat) / (45045 * 2 ^ 520)), ((2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082E0AtanShifted : QI := ⟨((2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Rat) / (45045 * 2 ^ 520)), ((2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082E0AtanPositive : QI := ⟨((4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G018082E0AtanValue : QI := ⟨((214032734021 : Rat) / 137438953472), ((856130936085 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_74d7eddba8477603 : q11EdgeS000G018082E0AtanSeries.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e2749ae0ebc0d55 : q11EdgeS000G018082E0AtanSeries.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanSeries_exact : atser q11EdgeS000G018082E0AtanRatio = q11EdgeS000G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082E0AtanRatio q11EdgeS000G018082E0AtanDown q11EdgeS000G018082E0AtanUp q11EdgeS000G018082E0AtanH0 q11EdgeS000G018082E0AtanP6 q11EdgeS000G018082E0AtanSeries
    q11EdgeS000G018082E0AtanDown_exact q11EdgeS000G018082E0AtanUp_exact q11EdgeS000G018082E0AtanH0_exact q11EdgeS000G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0AtanDown = N3.frac (14847856459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082E0AtanUp = N3.frac (3711964115) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G018082E0AtanH0 = N3.frac (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7993e1b423cf3660
  have hBridge7 : q11EdgeS000G018082E0AtanP6 = N3.frac (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_600d5aa48c47ff06
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14847856459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14847856459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14847856459 : Int) * (8946952000775550911577565664273455500597776484576053145127523892314191558797632915761954511594116583365853211724803343198333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (132843059053078236611750296227779251796799773937550864567608970003174089593656712162207139201436894298727695569754015849812162352082847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) = N3.frac (132843059053078236611750296227779251796799773937550864567608970003174089593656712162207139201436894298727695569754015849812162352082847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14847856459 : Int) * (114806142400568461259854690493461019749148798246712720093081285166125954177752182163571856008574298992974006549657054088081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) = N3.frac (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat)) = N3.frac (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((132843059053078236611750296227779251796799773937550864567608970003174089593656712162207139201436894298727695569754015849812162352082847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) - ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat))) = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((132843059053078236611750296227779251796799773937550864567608970003174089593656712162207139201436894298727695569754015849812162352082847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1704625122975154192788824743644781099347125543799541336551516041165884136745675772038734976747527864684226298767433794776625830765179 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2087766252596143488436258685451641322864342570478820592187967456136737701035599285284613410549349422764158211489773287915478163414665018186175812908700450665171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) + ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat))) = N3.frac (2087766252596143488436258685451641322864342570478820592187967456136737701035599285284613410549349422764158211489773287915478163414665018186175812908700450665171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3711964115 : Int) * 1099511627776 - (14847856459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082E0AtanUp - q11EdgeS000G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2087766252596143488436258685451641322864342570478820592187967456136737701035599285284613410549349422764158211489773287915478163414665018186175812908700450665171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) + ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G018082E0AtanUp - q11EdgeS000G018082E0AtanDown)) = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082E0AtanSeries.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74d7eddba8477603
  have hBridge52 : q11EdgeS000G018082E0AtanSeries.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e2749ae0ebc0d55
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) - ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat))) = q11EdgeS000G018082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanH0) + ((q11EdgeS000G018082E0AtanDown * q11EdgeS000G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G018082E0AtanUp - q11EdgeS000G018082E0AtanDown)) = q11EdgeS000G018082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54893066d2ca9fe2 : q11EdgeS000G018082E0AtanShifted.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e653a578de83ff7c : q11EdgeS000G018082E0AtanShifted.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanShifted_exact : atanS q11EdgeS000G018082E0AtanReduced = q11EdgeS000G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082E0AtanReduced q11EdgeS000G018082E0AtanRatio q11EdgeS000G018082E0AtanIndex q11EdgeS000G018082E0AtanSeries q11EdgeS000G018082E0AtanShifted
    q11EdgeS000G018082E0AtanIndex_exact q11EdgeS000G018082E0AtanRatio_exact q11EdgeS000G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0AtanSeries.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74d7eddba8477603
  have hBridge5 : q11EdgeS000G018082E0AtanSeries.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e2749ae0ebc0d55
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082E0AtanSeries.lo) = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082E0AtanSeries.hi) = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082E0AtanShifted.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54893066d2ca9fe2
  have hBridge17 : q11EdgeS000G018082E0AtanShifted.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e653a578de83ff7c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082E0AtanSeries.lo) = q11EdgeS000G018082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082E0AtanSeries.hi) = q11EdgeS000G018082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3445126b8a2140af : q11EdgeS000G018082E0AtanPositive.lo = N3.frac (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8367b2c2856b7b66 : q11EdgeS000G018082E0AtanPositive.hi = N3.frac (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082E0AtanPositive_exact : atanP q11EdgeS000G018082E0AtanMagnitude = q11EdgeS000G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082E0AtanMagnitude q11EdgeS000G018082E0AtanReduced q11EdgeS000G018082E0AtanShifted q11EdgeS000G018082E0AtanPositive
    q11EdgeS000G018082E0AtanReduced_exact q11EdgeS000G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0AtanMagnitude = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (19250958041132261929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18990992203132261928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082E0AtanShifted.lo = N3.frac (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54893066d2ca9fe2
  have hBridge24 : q11EdgeS000G018082E0AtanShifted.hi = N3.frac (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e653a578de83ff7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2087766252736762651885242555514225370080375746721266195524311081627188426281924155259749752907668611176653207330667692027841924742990472250649353720322291643091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082E0AtanShifted.hi) = N3.frac (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2087766252596143488436246872399539105045786543923347133854948980556719170214136983278448130972281775231057983056384427547375901726414559869978010891693247974701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082E0AtanShifted.lo) = N3.frac (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082E0AtanPositive.lo = N3.frac (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3445126b8a2140af
  have hBridge46 : q11EdgeS000G018082E0AtanPositive.hi = N3.frac (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8367b2c2856b7b66
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082E0AtanShifted.hi) = q11EdgeS000G018082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082E0AtanShifted.lo) = q11EdgeS000G018082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082E0AtanValue_exact : atanI q11EdgeS000G018082E0AtanArgument = q11EdgeS000G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082E0AtanArgument q11EdgeS000G018082E0AtanMagnitude q11EdgeS000G018082E0AtanPositive q11EdgeS000G018082E0AtanValue
    q11EdgeS000G018082E0AtanMagnitude_exact q11EdgeS000G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0AtanArgument = N3.frac (19250958041132261929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (19250958041132261929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250958041132261929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082E0AtanPositive.lo = N3.frac (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3445126b8a2140af
  have hBridge10 : q11EdgeS000G018082E0AtanPositive.hi = N3.frac (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8367b2c2856b7b66
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712261872168 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 630410726948836733588455122274047821464812389637036424358659080128621300124007705584887630912444885659249034412481182944984607286109385262733606850919020480112748749737951232 rfl
  have hInt13 : (4592453614614203980189287432934029677460708497548934403002034784853047821509968815719556162819784206076589263680354697632125152083512305154520856749385054494073818815813968057 : Int) * 1099511627776 < ((1712261872168 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2318586871704797477106427475597936254767160429643160644486838113389185637056963600909450395263962169517984779318037685027219219136078765339010063654349817919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G018082E0AtanPositive.lo) = N3.frac (1712261872168) 1099511627776 := root129_rdn_cert (1712261872168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712261872170 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 630410743161370221262740310396308469790659357159940580867316078663417177356360895248727031987502004698613280224800119544318756539411221776019756577475520185878453218101428223 rfl
  have hInt17 : (4592453614616886077895549214809947961906718867928086175603145555723406426636983380010152812059815551026602366627747567878112983273300151729425808659446836076328867429570780999 : Int) * 1099511627776 ≤ (1712261872170 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2318586855492263989432142287475675606441313462120256487978181114854389759824610411245610994188905050478620533505718748427885069882776928825723913927793318214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G018082E0AtanPositive.hi) = N3.frac (1712261872170) 1099511627776 := root129_rup_cert (1712261872170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082E0AtanValue.lo = N3.frac (214032734021) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G018082E0AtanValue.hi = N3.frac (856130936085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712261872168 : Int) * 137438953472 = (214032734021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082E0AtanPositive.lo) = q11EdgeS000G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712261872170 : Int) * 549755813888 = (856130936085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082E0AtanPositive.hi) = q11EdgeS000G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082E0 : EV := ⟨⟨((-267072354771 : Rat) / 1099511627776), ((-66768088629 : Rat) / 274877906944)⟩, ⟨((965381229955 : Rat) / 1099511627776), ((1930762460121 : Rat) / 2199023255552)⟩, ⟨((214032734021 : Rat) / 137438953472), ((856130936085 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G018082E0AtU_exact : edge q11EdgeS000G018082E0U q11EdgeS000G018082Y = q11EdgeS000G018082E0 := by
  refine q11Edge082_exact q11EdgeS000G018082E0U q11EdgeS000G018082Y q11EdgeS000G018082E0LogArgument q11EdgeS000G018082E0AtanArgument q11EdgeS000G018082E0LogValue q11EdgeS000G018082E0AtanValue q11EdgeS000G018082E0
    q11EdgeS000G018082E0LogArgument_exact q11EdgeS000G018082E0AtanArgument_exact q11EdgeS000G018082E0LogValue_exact q11EdgeS000G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082E0U = N3.frac (19250958041132261929) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (19250958041132261929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19250958041132261929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082E0LogValue.lo = N3.frac (965381229955) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G018082E0LogValue.hi = N3.frac (1930762460121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965381229955 : Int) * (1099511627776 : Int) = (965381229955 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) = N3.frac (965381229955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930762460121 : Int) * (2199023255552 : Int) = (1930762460121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) = N3.frac (1930762460121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082E0AtanValue.lo = N3.frac (214032734021) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G018082E0AtanValue.hi = N3.frac (856130936085) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965381229955 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134130397821 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134130397821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19250958041132261929 : Int) * (-134130397821 : Int) * (8797864237843962212625940480000 : Int) = (-2582138660492449173814342856709 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-2582138660492449173814342856709) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (214032734021 : Int) * (1718332858953898869653504 : Int) = (86939373530000585309375 : Int) * 1600322182247321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.lo) = N3.frac (86939373530000585309375) (1718332858953898869653504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2582138660492449173814342856709 : Int) * 1718332858953898869653504 + (86939373530000585309375 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-2137009068018846177030342856709 : Int) * 8797864237843962212625940480000 * 1718332858953898869653504 := rfl
  have hBridge57 : ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.lo)) = N3.frac (-2137009068018846177030342856709) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930762460121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268260795431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268260795431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19250958041132261929 : Int) * (-268260795431 : Int) * (17595728475687924425251880960000 : Int) = (-5164277316922946200949778446399 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5164277316922946200949778446399) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (856130936085 : Int) * (6873331435815595478614016 : Int) = (347757494120408537859375 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.hi) = N3.frac (347757494120408537859375) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5164277316922946200949778446399 : Int) * 6873331435815595478614016 + (347757494120408537859375 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (-4274018131974700344029778446399 : Int) * 17595728475687924425251880960000 * 6873331435815595478614016 := rfl
  have hBridge77 : ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.hi)) = N3.frac (-4274018131974700344029778446399) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-267072354771 : Int) * 8797864237843962212625940480000 ≤ (-2137009068018846177030342856709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7081936638766375268603517730816 rfl
  have hInt80 : (-2137009068018846177030342856709 : Int) * 1099511627776 < ((-267072354771 : Int)+1) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1715927599077586944022422749183 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.lo))) = N3.frac (-267072354771) 1099511627776 := root129_rdn_cert (-267072354771 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-267072354516 : Int)-1) * 17595728475687924425251880960000 < (-4274018131974700344029778446399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12155799042764915753397440741375 rfl
  have hInt84 : (-4274018131974700344029778446399 : Int) * 1099511627776 ≤ (-267072354516 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5439929432923008671854440218624 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.hi))) = N3.frac (-267072354516) 1099511627776 := root129_rup_cert (-267072354516 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082E0.g.lo = N3.frac (-267072354771) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-267072354771 : Int) * 1099511627776 = (-267072354771 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.lo))) = q11EdgeS000G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082E0.g.hi = N3.frac (-66768088629) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-267072354516 : Int) * 274877906944 = (-66768088629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082E0AtanValue.hi))) = q11EdgeS000G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082E0.l.lo = N3.frac (965381229955) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965381229955 : Int) * 1099511627776 = (965381229955 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.lo) = q11EdgeS000G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082E0.l.hi = N3.frac (1930762460121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930762460121 : Int) * 2199023255552 = (1930762460121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082E0LogValue.hi) = q11EdgeS000G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082E0.a.lo = N3.frac (214032734021) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214032734021 : Int) * 137438953472 = (214032734021 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G018082E0AtanValue.lo = q11EdgeS000G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082E0.a.hi = N3.frac (856130936085) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856130936085 : Int) * 549755813888 = (856130936085 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G018082E0AtanValue.hi = q11EdgeS000G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082E0_exact : edge (q11EdgeS000G018082X) q11EdgeS000G018082Y = q11EdgeS000G018082E0 := by
  rw [q11EdgeS000G018082E0U_exact]
  exact q11EdgeS000G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
