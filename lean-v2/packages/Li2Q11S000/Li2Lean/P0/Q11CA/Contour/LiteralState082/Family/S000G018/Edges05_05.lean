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
def q11EdgeS000G018082P05U : Rat := ((6124774246900116277 : Rat) / 4000805455618302500)
def q11EdgeS000G018082P05LogArgument : Rat := ((37529755134722647061360213596120340729 : Rat) / 16006444293705173055062572981506250000)
def q11EdgeS000G018082P05AtanArgument : Rat := ((6124774246900116277 : Rat) / 129982919000000000)
theorem q11EdgeS000G018082P05U_exact : q11EdgeS000G018082X - pinnedEdge 5 = q11EdgeS000G018082P05U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (28 : Int) * 8001610911236605000) * (4000805455618302500 : Int) = (6124774246900116277 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 5) = N3.frac (6124774246900116277) (4000805455618302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P05U = N3.frac (6124774246900116277) (4000805455618302500) := rfl
  have hInt9 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6124774246900116277 : Int) * 4000805455618302500 = (6124774246900116277 : Int) * 4000805455618302500 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 5) = q11EdgeS000G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P05LogArgument_exact : q11EdgeS000G018082P05U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P05LogArgument := by
  have hBridge1 : q11EdgeS000G018082P05U = N3.frac (6124774246900116277) (4000805455618302500) := rfl
  have hInt2 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6124774246900116277 : Int) * (6124774246900116277 : Int) * (16006444293705173055062572981506250000 : Int) = (37512859575490886500360213596120340729 : Int) * 4000805455618302500 * 4000805455618302500 := rfl
  have hBridge6 : (q11EdgeS000G018082P05U * q11EdgeS000G018082P05U) = N3.frac (37512859575490886500360213596120340729) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05U ^ 2) = (q11EdgeS000G018082P05U * q11EdgeS000G018082P05U) := pow_two q11EdgeS000G018082P05U
  have hBridge8 : (q11EdgeS000G018082P05U ^ 2) = N3.frac (37512859575490886500360213596120340729) (16006444293705173055062572981506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37512859575490886500360213596120340729 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 16006444293705173055062572981506250000) * (16006444293705173055062572981506250000 : Int) = (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P05U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P05LogArgument = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := rfl
  have hInt23 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 = (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P05U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P05AtanArgument_exact : q11EdgeS000G018082P05U / q11EdgeS000G018082Y = q11EdgeS000G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P05U = N3.frac (6124774246900116277) (4000805455618302500) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6124774246900116277 : Int) * 1600322182247321 * (129982919000000000 : Int) = (6124774246900116277 : Int) * 4000805455618302500 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P05U / q11EdgeS000G018082Y) = N3.frac (6124774246900116277) (129982919000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P05AtanArgument = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hInt10 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124774246900116277 : Int) * 129982919000000000 = (6124774246900116277 : Int) * 129982919000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P05U / q11EdgeS000G018082Y) = q11EdgeS000G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P05LogK : Int := 1
def q11EdgeS000G018082P05LogDown : Rat := ((644496700845 : Rat) / 549755813888)
def q11EdgeS000G018082P05LogUp : Rat := ((1288993401691 : Rat) / 1099511627776)
def q11EdgeS000G018082P05LogY : Rat := ((94740886957 : Rat) / 1194252514733)
theorem q11EdgeS000G018082P05LogK_exact : logRed q11EdgeS000G018082P05LogArgument = q11EdgeS000G018082P05LogK := by
  have hBridge1 : q11EdgeS000G018082P05LogArgument = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := rfl
  have hInt2 : (16006444293705173055062572981506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4384809723773090876647183815122500631 : Int) * 37529755134722647061360213596120340729 + (10280911377067766824096370231449115078 : Int) * 16006444293705173055062572981506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P05LogArgument.num = (37529755134722647061360213596120340729 : Int) ∧ q11EdgeS000G018082P05LogArgument.den = (16006444293705173055062572981506250000 : Nat) := N3.canonical hInt2 (-4384809723773090876647183815122500631) (10280911377067766824096370231449115078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 37529755134722647061360213596120340729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37529755134722647061360213596120340729 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37529755134722647061360213596120340729 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16006444293705173055062572981506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16006444293705173055062572981506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16006444293705173055062572981506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32012888587410346110125145963012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37529755134722647061360213596120340729 : Int) * 1 * (32012888587410346110125145963012500000 : Int) = (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P05LogArgument / pow2z (1 : Int)) = N3.frac (37529755134722647061360213596120340729) (32012888587410346110125145963012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32012888587410346110125145963012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32012888587410346110125145963012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37529755134722647061360213596120340729 : Int) * 3 ≤ (4 : Int) * 32012888587410346110125145963012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15462288945473443256419943063688977813 rfl
  have hBridge42 : (q11EdgeS000G018082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32012888587410346110125145963012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32012888587410346110125145963012499999 rfl
  have hInt45 : (2 : Int) * 32012888587410346110125145963012500000 ≤ (37529755134722647061360213596120340729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48563488229347248963830348862336022187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37529755134722647061360213596120340729 : Int) - (Nat.log2 16006444293705173055062572981506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G018082P05LogDown_exact : rdn (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK) = q11EdgeS000G018082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogArgument = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := rfl
  have hInt10 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32012888587410346110125145963012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37529755134722647061360213596120340729 : Int) * 1 * (32012888587410346110125145963012500000 : Int) = (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK) = N3.frac (37529755134722647061360213596120340729) (32012888587410346110125145963012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32012888587410346110125145963012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288993401690 : Int) * 32012888587410346110125145963012500000 ≤ (37529755134722647061360213596120340729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4550908337240157282069178335415488704 rfl
  have hInt18 : (37529755134722647061360213596120340729 : Int) * 1099511627776 < ((1288993401690 : Int)+1) * 32012888587410346110125145963012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27461980250170188828055967627597011295 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK)) = N3.frac (1288993401690) 1099511627776 := root129_rdn_cert (1288993401690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P05LogDown = N3.frac (644496700845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288993401690 : Int) * 549755813888 = (644496700845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK)) = q11EdgeS000G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P05LogUp_exact : rup (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK) = q11EdgeS000G018082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogArgument = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := rfl
  have hInt10 : (16006444293705173055062572981506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32012888587410346110125145963012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37529755134722647061360213596120340729 : Int) * 1 * (32012888587410346110125145963012500000 : Int) = (37529755134722647061360213596120340729 : Int) * 16006444293705173055062572981506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK) = N3.frac (37529755134722647061360213596120340729) (32012888587410346110125145963012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32012888587410346110125145963012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288993401691 : Int)-1) * 32012888587410346110125145963012500000 < (37529755134722647061360213596120340729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4550908337240157282069178335415488703 rfl
  have hInt18 : (37529755134722647061360213596120340729 : Int) * 1099511627776 ≤ (1288993401691 : Int) * 32012888587410346110125145963012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27461980250170188828055967627597011296 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK)) = N3.frac (1288993401691) 1099511627776 := root129_rup_cert (1288993401691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P05LogUp = N3.frac (1288993401691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288993401691 : Int) * 1099511627776 = (1288993401691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P05LogArgument / pow2z q11EdgeS000G018082P05LogK)) = q11EdgeS000G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P05LogY_exact : logCoordinate q11EdgeS000G018082P05LogDown = q11EdgeS000G018082P05LogY := by
  have hBridge1 : q11EdgeS000G018082P05LogDown = N3.frac (644496700845) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644496700845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94740886957 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P05LogDown - (1 : Rat)) = N3.frac (94740886957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644496700845 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194252514733 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P05LogDown + (1 : Rat)) = N3.frac (1194252514733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94740886957 : Int) * 549755813888 * (1194252514733 : Int) = (94740886957 : Int) * 549755813888 * (1194252514733 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P05LogDown - (1 : Rat)) / (q11EdgeS000G018082P05LogDown + (1 : Rat))) = N3.frac (94740886957) (1194252514733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P05LogDown = ((q11EdgeS000G018082P05LogDown - (1 : Rat)) / (q11EdgeS000G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P05LogDown = N3.frac (94740886957) (1194252514733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt23 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94740886957 : Int) * 1194252514733 = (94740886957 : Int) * 1194252514733 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P05LogDown = q11EdgeS000G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P05LogH0 : Rat := ((20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652 : Rat) / 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785)
def q11EdgeS000G018082P05LogH1 : Rat := ((4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683 : Rat) / 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065)
def q11EdgeS000G018082P05LogH2 : Rat := ((2019610750917591233267854793947703908855629977142798513295390120514046155872 : Rat) / 10052642211419092467792635037182182037289192747369333225807253407723330171585)
def q11EdgeS000G018082P05LogH3 : Rat := ((202372435868708656263540940502984130729062624079839 : Rat) / 1409671412079237959871924980521948742844262772674053)
def q11EdgeS000G018082P05LogH4 : Rat := ((15769412279359629677152820 : Rat) / 141197667825663343824067611)
def q11EdgeS000G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P05LogP1 : Rat := ((8975835661399052719849 : Rat) / 1426239068946094382061289)
def q11EdgeS000G018082P05LogP2 : Rat := ((80565625820442970188038636543596884478582801 : Rat) / 2034157881788222164317352064245236281160552341521)
def q11EdgeS000G018082P05LogP3 : Rat := ((723143817322064326740541658893363537790780797173687579928002717049 : Rat) / 2901195443410993497198451670182447918409579436470226039194012527481480569)
def q11EdgeS000G018082P05LogP4 : Rat := ((6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601 : Rat) / 4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441)
def q11EdgeS000G018082P05LogP5 : Rat := ((58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249 : Rat) / 5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449)
def q11EdgeS000G018082P05LogP6 : Rat := ((522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401 : Rat) / 8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761)
theorem q11EdgeS000G018082P05LogH6_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 6 0 = q11EdgeS000G018082P05LogH6 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P05LogH5_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 5 1 = q11EdgeS000G018082P05LogH5 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426239068946094382061289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH6)) = q11EdgeS000G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 5 0 q11EdgeS000G018082P05LogH6 q11EdgeS000G018082P05LogH5 q11EdgeS000G018082P05LogH6_exact hBridge32
theorem q11EdgeS000G018082P05LogH4_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 4 2 = q11EdgeS000G018082P05LogH4 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH4 = N3.frac (15769412279359629677152820) (141197667825663343824067611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15688629758407038202674179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (1 : Int) * (15688629758407038202674179 : Int) = (8975835661399052719849 : Int) * 1426239068946094382061289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH5) = N3.frac (8975835661399052719849) (15688629758407038202674179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15688629758407038202674179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141197667825663343824067611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15688629758407038202674179 + (8975835661399052719849 : Int) * 9) * (141197667825663343824067611 : Int) = (15769412279359629677152820 : Int) * 9 * 15688629758407038202674179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH5)) = N3.frac (15769412279359629677152820) (141197667825663343824067611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141197667825663343824067611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141197667825663343824067611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15769412279359629677152820 : Int) * 141197667825663343824067611 = (15769412279359629677152820 : Int) * 141197667825663343824067611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH5)) = q11EdgeS000G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 4 1 q11EdgeS000G018082P05LogH5 q11EdgeS000G018082P05LogH4 q11EdgeS000G018082P05LogH5_exact hBridge32
theorem q11EdgeS000G018082P05LogH3_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 3 3 = q11EdgeS000G018082P05LogH3 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH3 = N3.frac (202372435868708656263540940502984130729062624079839) (1409671412079237959871924980521948742844262772674053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH4 = N3.frac (15769412279359629677152820) (141197667825663343824067611) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141197667825663343824067611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201381630297033994267417854360278391834894681810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (15769412279359629677152820 : Int) * (201381630297033994267417854360278391834894681810579 : Int) = (141543653096380285160440877529391270595420324180 : Int) * 1426239068946094382061289 * 141197667825663343824067611 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH4) = N3.frac (141543653096380285160440877529391270595420324180) (201381630297033994267417854360278391834894681810579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201381630297033994267417854360278391834894681810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1409671412079237959871924980521948742844262772674053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201381630297033994267417854360278391834894681810579 + (141543653096380285160440877529391270595420324180 : Int) * 7) * (1409671412079237959871924980521948742844262772674053 : Int) = (202372435868708656263540940502984130729062624079839 : Int) * 7 * 201381630297033994267417854360278391834894681810579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH4)) = N3.frac (202372435868708656263540940502984130729062624079839) (1409671412079237959871924980521948742844262772674053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1409671412079237959871924980521948742844262772674053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1409671412079237959871924980521948742844262772674053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202372435868708656263540940502984130729062624079839 : Int) * 1409671412079237959871924980521948742844262772674053 = (202372435868708656263540940502984130729062624079839 : Int) * 1409671412079237959871924980521948742844262772674053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH4)) = q11EdgeS000G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 3 2 q11EdgeS000G018082P05LogH4 q11EdgeS000G018082P05LogH3 q11EdgeS000G018082P05LogH4_exact hBridge32
theorem q11EdgeS000G018082P05LogH2_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 2 4 = q11EdgeS000G018082P05LogH2 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH2 = N3.frac (2019610750917591233267854793947703908855629977142798513295390120514046155872) (10052642211419092467792635037182182037289192747369333225807253407723330171585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH3 = N3.frac (202372435868708656263540940502984130729062624079839) (1409671412079237959871924980521948742844262772674053) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1409671412079237959871924980521948742844262772674053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2010528442283818493558527007436436407457838549473866645161450681544666034317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (202372435868708656263540940502984130729062624079839 : Int) * (2010528442283818493558527007436436407457838549473866645161450681544666034317 : Int) = (1816461726754547941865557302253500279558285533786373626787887793876024311 : Int) * 1426239068946094382061289 * 1409671412079237959871924980521948742844262772674053 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH3) = N3.frac (1816461726754547941865557302253500279558285533786373626787887793876024311) (2010528442283818493558527007436436407457838549473866645161450681544666034317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2010528442283818493558527007436436407457838549473866645161450681544666034317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10052642211419092467792635037182182037289192747369333225807253407723330171585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2010528442283818493558527007436436407457838549473866645161450681544666034317 + (1816461726754547941865557302253500279558285533786373626787887793876024311 : Int) * 5) * (10052642211419092467792635037182182037289192747369333225807253407723330171585 : Int) = (2019610750917591233267854793947703908855629977142798513295390120514046155872 : Int) * 5 * 2010528442283818493558527007436436407457838549473866645161450681544666034317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH3)) = N3.frac (2019610750917591233267854793947703908855629977142798513295390120514046155872) (10052642211419092467792635037182182037289192747369333225807253407723330171585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10052642211419092467792635037182182037289192747369333225807253407723330171585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10052642211419092467792635037182182037289192747369333225807253407723330171585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2019610750917591233267854793947703908855629977142798513295390120514046155872 : Int) * 10052642211419092467792635037182182037289192747369333225807253407723330171585 = (2019610750917591233267854793947703908855629977142798513295390120514046155872 : Int) * 10052642211419092467792635037182182037289192747369333225807253407723330171585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH3)) = q11EdgeS000G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 2 3 q11EdgeS000G018082P05LogH3 q11EdgeS000G018082P05LogH2 q11EdgeS000G018082P05LogH3_exact hBridge32
theorem q11EdgeS000G018082P05LogH1_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 1 5 = q11EdgeS000G018082P05LogH1 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH1 = N3.frac (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683) (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH2 = N3.frac (2019610750917591233267854793947703908855629977142798513295390120514046155872) (10052642211419092467792635037182182037289192747369333225807253407723330171585) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10052642211419092467792635037182182037289192747369333225807253407723330171585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (2019610750917591233267854793947703908855629977142798513295390120514046155872 : Int) * (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) = (18127694200231035026976526678580743382041881958156313724429716719210982152820516159900644602303328 : Int) * 1426239068946094382061289 * 10052642211419092467792635037182182037289192747369333225807253407723330171585 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH2) = N3.frac (18127694200231035026976526678580743382041881958156313724429716719210982152820516159900644602303328) (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 + (18127694200231035026976526678580743382041881958156313724429716719210982152820516159900644602303328 : Int) * 3) * (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) = (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683 : Int) * 3 * 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH2)) = N3.frac (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683) (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683 : Int) * 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 = (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683 : Int) * 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH2)) = q11EdgeS000G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 1 4 q11EdgeS000G018082P05LogH2 q11EdgeS000G018082P05LogH1 q11EdgeS000G018082P05LogH2_exact hBridge32
theorem q11EdgeS000G018082P05LogH0_exact : hsum (q11EdgeS000G018082P05LogY ^ 2) 0 6 = q11EdgeS000G018082P05LogH0 := by
  have hBridge1 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt2 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge6 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge8 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P05LogH0 = N3.frac (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652) (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P05LogH1 = N3.frac (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683) (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065) := rfl
  have hInt19 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8975835661399052719849 : Int) * (4797284716887755608282364470847798531042923833709781578471582858781492766736676957011107217387727683 : Int) * (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) = (43059639239725775237237692792765345931551028943045757030973337829572051346641541189927851190602612585629830299694900879867 : Int) * 1426239068946094382061289 * 14337471068062573719766163832507653362982645855254875794241459426186845353751569322553619718356273065 := rfl
  have hBridge23 : ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH1) = N3.frac (43059639239725775237237692792765345931551028943045757030973337829572051346641541189927851190602612585629830299694900879867) (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 + (43059639239725775237237692792765345931551028943045757030973337829572051346641541189927851190602612585629830299694900879867 : Int) * 1) * (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) = (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652 : Int) * 1 * 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH1)) = N3.frac (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652) (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652 : Int) * 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 = (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652 : Int) * 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P05LogY ^ 2) * q11EdgeS000G018082P05LogH1)) = q11EdgeS000G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 0 5 q11EdgeS000G018082P05LogH1 q11EdgeS000G018082P05LogH0 q11EdgeS000G018082P05LogH1_exact hBridge32
theorem q11EdgeS000G018082P05LogP0_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P05LogP0 := by
  have hBridge1 : q11EdgeS000G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P05LogP1_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P05LogP1 := by
  have hBridge1 : q11EdgeS000G018082P05LogP1 = N3.frac (8975835661399052719849) (1426239068946094382061289) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8975835661399052719849 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP0 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8975835661399052719849 : Int) * 1426239068946094382061289 = (8975835661399052719849 : Int) * 1426239068946094382061289 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP0 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 0 q11EdgeS000G018082P05LogP0 q11EdgeS000G018082P05LogP1 q11EdgeS000G018082P05LogP0_exact hBridge19
theorem q11EdgeS000G018082P05LogP2_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P05LogP2 := by
  have hBridge1 : q11EdgeS000G018082P05LogP2 = N3.frac (80565625820442970188038636543596884478582801) (2034157881788222164317352064245236281160552341521) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP1 = N3.frac (8975835661399052719849) (1426239068946094382061289) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2034157881788222164317352064245236281160552341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8975835661399052719849 : Int) * (8975835661399052719849 : Int) * (2034157881788222164317352064245236281160552341521 : Int) = (80565625820442970188038636543596884478582801 : Int) * 1426239068946094382061289 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP1 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (80565625820442970188038636543596884478582801) (2034157881788222164317352064245236281160552341521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2034157881788222164317352064245236281160552341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034157881788222164317352064245236281160552341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80565625820442970188038636543596884478582801 : Int) * 2034157881788222164317352064245236281160552341521 = (80565625820442970188038636543596884478582801 : Int) * 2034157881788222164317352064245236281160552341521 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP1 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 1 q11EdgeS000G018082P05LogP1 q11EdgeS000G018082P05LogP2 q11EdgeS000G018082P05LogP1_exact hBridge19
theorem q11EdgeS000G018082P05LogP3_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P05LogP3 := by
  have hBridge1 : q11EdgeS000G018082P05LogP3 = N3.frac (723143817322064326740541658893363537790780797173687579928002717049) (2901195443410993497198451670182447918409579436470226039194012527481480569) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP2 = N3.frac (80565625820442970188038636543596884478582801) (2034157881788222164317352064245236281160552341521) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (2034157881788222164317352064245236281160552341521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2901195443410993497198451670182447918409579436470226039194012527481480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80565625820442970188038636543596884478582801 : Int) * (8975835661399052719849 : Int) * (2901195443410993497198451670182447918409579436470226039194012527481480569 : Int) = (723143817322064326740541658893363537790780797173687579928002717049 : Int) * 2034157881788222164317352064245236281160552341521 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP2 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (723143817322064326740541658893363537790780797173687579928002717049) (2901195443410993497198451670182447918409579436470226039194012527481480569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2901195443410993497198451670182447918409579436470226039194012527481480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2901195443410993497198451670182447918409579436470226039194012527481480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723143817322064326740541658893363537790780797173687579928002717049 : Int) * 2901195443410993497198451670182447918409579436470226039194012527481480569 = (723143817322064326740541658893363537790780797173687579928002717049 : Int) * 2901195443410993497198451670182447918409579436470226039194012527481480569 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP2 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 2 q11EdgeS000G018082P05LogP2 q11EdgeS000G018082P05LogP3 q11EdgeS000G018082P05LogP2_exact hBridge19
theorem q11EdgeS000G018082P05LogP4_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P05LogP4 := by
  have hBridge1 : q11EdgeS000G018082P05LogP4 = N3.frac (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601) (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP3 = N3.frac (723143817322064326740541658893363537790780797173687579928002717049) (2901195443410993497198451670182447918409579436470226039194012527481480569) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (2901195443410993497198451670182447918409579436470226039194012527481480569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723143817322064326740541658893363537790780797173687579928002717049 : Int) * (8975835661399052719849 : Int) * (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 : Int) = (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601 : Int) * 2901195443410993497198451670182447918409579436470226039194012527481480569 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP3 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601) (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601 : Int) * 4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 = (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601 : Int) * 4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP3 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 3 q11EdgeS000G018082P05LogP3 q11EdgeS000G018082P05LogP4 q11EdgeS000G018082P05LogP3_exact hBridge19
theorem q11EdgeS000G018082P05LogP5_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P05LogP5 := by
  have hBridge1 : q11EdgeS000G018082P05LogP5 = N3.frac (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249) (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP4 = N3.frac (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601) (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6490820063839627013238067885536300408656498555516928964620075041020566948225665413005601 : Int) * (8975835661399052719849 : Int) * (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 : Int) = (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249 : Int) * 4137798288041146816671331553393262153818945412771969926188011378408901977994680901169875820593441 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP4 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249) (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249 : Int) * 5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 = (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249 : Int) * 5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP4 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 4 q11EdgeS000G018082P05LogP4 q11EdgeS000G018082P05LogP5 q11EdgeS000G018082P05LogP4_exact hBridge19
theorem q11EdgeS000G018082P05LogP6_exact : (q11EdgeS000G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P05LogP6 := by
  have hBridge1 : q11EdgeS000G018082P05LogP6 = N3.frac (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401) (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761) := rfl
  have hBridge2 : q11EdgeS000G018082P05LogP5 = N3.frac (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249) (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449) := rfl
  have hBridge3 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hInt4 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge8 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge10 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge9.trans hBridge8
  have hInt11 : (5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58260534200736200130886831783513934636296833920099345222388647097183811086387605774947411996224993976920874249 : Int) * (8975835661399052719849 : Int) * (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 : Int) = (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401 : Int) * 5901489577822548495879035084396283022114072946212013428384059280758121185669365486982682219847757238005882955316813405449 * 1426239068946094382061289 := rfl
  have hBridge15 : (q11EdgeS000G018082P05LogP5 * (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401) (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401 : Int) * 8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 = (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401 : Int) * 8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 := rfl
  have hBridge19 : (q11EdgeS000G018082P05LogP5 * (q11EdgeS000G018082P05LogY ^ 2)) = q11EdgeS000G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05LogY ^ 2) 5 q11EdgeS000G018082P05LogP5 q11EdgeS000G018082P05LogP6 q11EdgeS000G018082P05LogP5_exact hBridge19
def q11EdgeS000G018082P05LogPositive : QI := ⟨((936940784191 : Rat) / 1099511627776), ((936940784193 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P05LogPositive_exact : logPos q11EdgeS000G018082P05LogArgument q11EdgeS000G018082P05LogK = q11EdgeS000G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P05LogArgument q11EdgeS000G018082P05LogK q11EdgeS000G018082P05LogDown q11EdgeS000G018082P05LogUp q11EdgeS000G018082P05LogY q11EdgeS000G018082P05LogH0 q11EdgeS000G018082P05LogP6 q11EdgeS000G018082P05LogPositive
    q11EdgeS000G018082P05LogDown_exact q11EdgeS000G018082P05LogUp_exact q11EdgeS000G018082P05LogY_exact q11EdgeS000G018082P05LogH0_exact q11EdgeS000G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05LogDown = N3.frac (644496700845) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P05LogUp = N3.frac (1288993401691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P05LogY = N3.frac (94740886957) (1194252514733) := rfl
  have hBridge7 : q11EdgeS000G018082P05LogH0 = N3.frac (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652) (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785) := rfl
  have hBridge8 : q11EdgeS000G018082P05LogP6 = N3.frac (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401) (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644496700845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644496700844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1194252514733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194252514732 rfl
  have hInt15 : (0 : Int) * 1194252514733 ≤ (94740886957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94740886957 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94740886957 : Int) * (20491721026394856313458094260225886017556813787567672286381738745656461959690992953584921742963081442276014270472453350760652 : Int) * (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) = (1941403825316055095239591066064711208474517012373047852071714041051345837279655054066672618749756709147056388791349525886870801095615964 : Int) * 1194252514733 * 20448661387155130538220856567433120671625262758624626529350765407826889908344351412394993891772478829690384440172758449880785 := rfl
  have hBridge21 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0) = N3.frac (1941403825316055095239591066064711208474517012373047852071714041051345837279655054066672618749756709147056388791349525886870801095615964) (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1941403825316055095239591066064711208474517012373047852071714041051345837279655054066672618749756709147056388791349525886870801095615964 : Int) * (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) = (3882807650632110190479182132129422416949034024746095704143428082102691674559310108133345237499513418294112777582699051773741602191231928 : Int) * 1 * 24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) = N3.frac (3882807650632110190479182132129422416949034024746095704143428082102691674559310108133345237499513418294112777582699051773741602191231928) (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10051945791131663856162593027703243680982855442619665709917875137201541749027208703323930909556171701552123473402450200052815891985405314137954244277450390813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94740886957 : Int) * (522936980531127142221106358278156186414525962056627985682989078675724777613755642025496894580111442459593748426514711592326355268401 : Int) * (10051945791131663856162593027703243680982855442619665709917875137201541749027208703323930909556171701552123473402450200052815891985405314137954244277450390813 : Int) = (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 1194252514733 * 8416935000868711171518478159117527459816348198681106130193688956948319008172580552200896907463335905844698313457589536452424635017999264324563761 := rfl
  have hBridge31 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) = N3.frac (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757) (10051945791131663856162593027703243680982855442619665709917875137201541749027208703323930909556171701552123473402450200052815891985405314137954244277450390813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1194252514733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94740886957 : Int) * (94740886957 : Int) * (1426239068946094382061289 : Int) = (8975835661399052719849 : Int) * 1194252514733 * 1194252514733 := rfl
  have hBridge36 : (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) = N3.frac (8975835661399052719849) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082P05LogY ^ 2) = (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogY) := pow_two q11EdgeS000G018082P05LogY
  have hBridge38 : (q11EdgeS000G018082P05LogY ^ 2) = N3.frac (8975835661399052719849) (1426239068946094382061289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1426239068946094382061289 - (8975835661399052719849 : Int) * 1) * (1426239068946094382061289 : Int) = (1417263233284695329341440 : Int) * 1 * 1426239068946094382061289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2)) = N3.frac (1417263233284695329341440) (1426239068946094382061289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10051945791131663856162593027703243680982855442619665709917875137201541749027208703323930909556171701552123473402450200052815891985405314137954244277450390813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1426239068946094382061289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9988685279298146133843320557918191443056999015070751308403219842866915040910667811972242129719157297672751342169395543727141049281224420403929236302704148480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1417263233284695329341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 1426239068946094382061289 * (9988685279298146133843320557918191443056999015070751308403219842866915040910667811972242129719157297672751342169395543727141049281224420403929236302704148480 : Int) = (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 10051945791131663856162593027703243680982855442619665709917875137201541749027208703323930909556171701552123473402450200052815891985405314137954244277450390813 * (1417263233284695329341440 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))) = N3.frac (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757) (9988685279298146133843320557918191443056999015070751308403219842866915040910667811972242129719157297672751342169395543727141049281224420403929236302704148480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9988685279298146133843320557918191443056999015070751308403219842866915040910667811972242129719157297672751342169395543727141049281224420403929236302704148480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * (4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 : Int) = (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 1 * 9988685279298146133843320557918191443056999015070751308403219842866915040910667811972242129719157297672751342169395543727141049281224420403929236302704148480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2)))) = N3.frac (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757) (4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G018082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G018082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G018082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288993401691 : Int) * 549755813888 - (644496700845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288993401690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644496700845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1288993401690 : Int) = (1 : Int) * 1099511627776 * (644496700845 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) / q11EdgeS000G018082P05LogDown) = N3.frac (1) (1288993401690) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3882807650632110190479182132129422416949034024746095704143428082102691674559310108133345237499513418294112777582699051773741602191231928 : Int) * 4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 - (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405) * (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) = (183432017505235761616312370969239027822260493169427231739550758349120446992717188911884290263866370330017667583643125043113868359773067334903534099457666046677 : Int) * 24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 * 4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) = N3.frac (183432017505235761616312370969239027822260493169427231739550758349120446992717188911884290263866370330017667583643125043113868359773067334903534099457666046677) (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((183432017505235761616312370969239027822260493169427231739550758349120446992717188911884290263866370330017667583643125043113868359773067334903534099457666046677 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) * (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Int) = (93756787442394725159164883065310325665967902468239848320206793144490037559654953246982528164001894433261544709815151567178565245979473507903941837322109199961237981110399173 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogK : Rat) * L2.lo)) = N3.frac (93756787442394725159164883065310325665967902468239848320206793144490037559654953246982528164001894433261544709815151567178565245979473507903941837322109199961237981110399173) (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3882807650632110190479182132129422416949034024746095704143428082102691674559310108133345237499513418294112777582699051773741602191231928 : Int) * 4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 + (49543513358134426400964299389104736419488823313948663224194682740682420415948787489358559801168884150526581359820326912466048693135400535145757 : Int) * 24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405) * (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) = (183432017505258650719483829074236273328578259557653035575921802631530024936143384190116458603686453984645807608120668323702105350806626649399762654504903386411 : Int) * 24420865284533610750053141727406302752882315967699353017060097622135609593778581554768581801549457281038746441465851167731502430306105405 * 4994342639649073066921660278959095721528499507535375654201609921433457520455333905986121064859578648836375671084697771863570524640612210201964618151352074240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) = N3.frac (183432017505258650719483829074236273328578259557653035575921802631530024936143384190116458603686453984645807608120668323702105350806626649399762654504903386411) (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288993401690 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((183432017505258650719483829074236273328578259557653035575921802631530024936143384190116458603686453984645807608120668323702105350806626649399762654504903386411 : Int) * 1288993401690 + (1 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) * (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) = (183432017506153684897507027732662063399885037304664485746102131707315685090627777225912109614613386393699296087255477897034860201504953804148428186098322777387 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 * 1288993401690 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) / q11EdgeS000G018082P05LogDown)) = N3.frac (183432017506153684897507027732662063399885037304664485746102131707315685090627777225912109614613386393699296087255477897034860201504953804148428186098322777387) (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((183432017506153684897507027732662063399885037304664485746102131707315685090627777225912109614613386393699296087255477897034860201504953804148428186098322777387 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440) * (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Int) = (93756787442482265145045577446373974982382110657219646171599964144440056430393093372817846542256994511459445717428802415739107793372552469709798435015804092011661968193163067 : Int) * 1153693149758935878458903524439551111673083386240671776120571891851128687225182132282793965982562667881202780020565185300484791191981420556653826792962329149440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) / q11EdgeS000G018082P05LogDown)) + ((q11EdgeS000G018082P05LogK : Rat) * L2.hi)) = N3.frac (93756787442482265145045577446373974982382110657219646171599964144440056430393093372817846542256994511459445717428802415739107793372552469709798435015804092011661968193163067) (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936940784191 : Int) * 110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 ≤ (93756787442394725159164883065310325665967902468239848320206793144490037559654953246982528164001894433261544709815151567178565245979473507903941837322109199961237981110399173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93311666265465024367679245390168350457506700777088095798130080188119593982277171609522573817241032813614987194677452366220036179321045995357080851112344714810934666354229248 rfl
  have hInt114 : (93756787442394725159164883065310325665967902468239848320206793144490037559654953246982528164001894433261544709815151567178565245979473507903941837322109199961237981110399173 : Int) * 1099511627776 < ((936940784191 : Int)+1) * 110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16713086328427633718992919950212424200036804533034563515126363965773751585920282107021955714482244076300744237337507474600733244352719240224682110557799285189065333645770751 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogK : Rat) * L2.lo))) = N3.frac (936940784191) 1099511627776 := root129_rdn_cert (936940784191 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936940784193 : Int)-1) * 110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 < (93756787442482265145045577446373974982382110657219646171599964144440056430393093372817846542256994511459445717428802415739107793372552469709798435015804092011661968193163067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79538146042742702137476970203203297119289755831698232010236499241436032818052099679451613838676781471495069581588295295269141367304800979998956099700481023136661391374548991 rfl
  have hInt118 : (93756787442482265145045577446373974982382110657219646171599964144440056430393093372817846542256994511459445717428802415739107793372552469709798435015804092011661968193163067 : Int) * 1099511627776 ≤ (936940784193 : Int) * 110024752593892658086672165340380774657543505310122659313256444153893345568197453716544529531723276889915731432014959840820769423673765235581762961670144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30486606551149955949195195137177477538253749478424427303019944912457312750145354037092915693046495418420661850426664545551628056368964255582806861969662976863338608625451008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) / q11EdgeS000G018082P05LogDown)) + ((q11EdgeS000G018082P05LogK : Rat) * L2.hi))) = N3.frac (936940784193) 1099511627776 := root129_rup_cert (936940784193 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082P05LogPositive.lo = N3.frac (936940784191) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G018082P05LogPositive.hi = N3.frac (936940784193) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936940784191 : Int) * 1099511627776 = (936940784191 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogK : Rat) * L2.lo))) = q11EdgeS000G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936940784193 : Int) * 1099511627776 = (936940784193 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P05LogY * q11EdgeS000G018082P05LogP6) / ((1 : Rat) - (q11EdgeS000G018082P05LogY ^ 2))))) + ((q11EdgeS000G018082P05LogUp - q11EdgeS000G018082P05LogDown) / q11EdgeS000G018082P05LogDown)) + ((q11EdgeS000G018082P05LogK : Rat) * L2.hi))) = q11EdgeS000G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082P05LogValue : QI := ⟨((936940784191 : Rat) / 1099511627776), ((936940784193 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P05LogValue_exact : logI q11EdgeS000G018082P05LogArgument = q11EdgeS000G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P05LogArgument q11EdgeS000G018082P05LogK q11EdgeS000G018082P05LogPositive q11EdgeS000G018082P05LogValue q11EdgeS000G018082P05LogK_exact q11EdgeS000G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05LogArgument = N3.frac (37529755134722647061360213596120340729) (16006444293705173055062572981506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16006444293705173055062572981506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16006444293705173055062572981506249999 rfl
  have hInt7 : (0 : Int) * 16006444293705173055062572981506250000 < (37529755134722647061360213596120340729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37529755134722647061360213596120340728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P05LogPositive.lo = N3.frac (936940784191) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082P05LogPositive.hi = N3.frac (936940784193) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P05LogValue.lo = N3.frac (936940784191) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082P05LogValue.hi = N3.frac (936940784193) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936940784191 : Int) * 1099511627776 = (936940784191 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082P05LogPositive.lo = q11EdgeS000G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936940784193 : Int) * 1099511627776 = (936940784193 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P05LogPositive.hi = q11EdgeS000G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P05AtanMagnitude : Rat := ((6124774246900116277 : Rat) / 129982919000000000)
def q11EdgeS000G018082P05AtanReduced : Rat := ((129982919000000000 : Rat) / 6124774246900116277)
def q11EdgeS000G018082P05AtanRatio : Rat := ((129982919000000000 : Rat) / 6124774246900116277)
def q11EdgeS000G018082P05AtanDown : Rat := ((23334367127 : Rat) / 1099511627776)
def q11EdgeS000G018082P05AtanUp : Rat := ((2916795891 : Rat) / 137438953472)
def q11EdgeS000G018082P05AtanIndex : Nat := 0
theorem q11EdgeS000G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P05AtanArgument = q11EdgeS000G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P05AtanArgument = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt5 : (0 : Int) * 129982919000000000 ≤ (6124774246900116277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6124774246900116277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P05AtanMagnitude = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hInt8 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6124774246900116277 : Int) * 129982919000000000 = (6124774246900116277 : Int) * 129982919000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P05AtanArgument = q11EdgeS000G018082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P05AtanMagnitude = q11EdgeS000G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P05AtanMagnitude = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt5 : (1 : Int) * 129982919000000000 < (6124774246900116277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5994791327900116276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (129982919000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 129982919000000000 * (6124774246900116277 : Int) = (129982919000000000 : Int) * 1 * (6124774246900116277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P05AtanMagnitude) = N3.frac (129982919000000000) (6124774246900116277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P05AtanReduced = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hInt14 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129982919000000000 : Int) * 6124774246900116277 = (129982919000000000 : Int) * 6124774246900116277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P05AtanMagnitude) = q11EdgeS000G018082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P05AtanIndex_exact : atIdx q11EdgeS000G018082P05AtanReduced = q11EdgeS000G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P05AtanReduced = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6124774246900116277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124774246900116276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (129982919000000000 : Int) * 8 < (1 : Int) * 6124774246900116277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5084910894900116276 rfl
  have hBridge13 : q11EdgeS000G018082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P05AtanIndex]
theorem q11EdgeS000G018082P05AtanRatio_exact : (q11EdgeS000G018082P05AtanReduced - (q11EdgeS000G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P05AtanReduced * ((q11EdgeS000G018082P05AtanIndex : Rat) / 4)) = q11EdgeS000G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P05AtanReduced = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129982919000000000 : Int) * 1 - (0 : Int) * 6124774246900116277) * (6124774246900116277 : Int) = (129982919000000000 : Int) * 6124774246900116277 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P05AtanReduced - ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (129982919000000000) (6124774246900116277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129982919000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6124774246900116277 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P05AtanReduced * ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P05AtanReduced * ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129982919000000000 : Int) * 1 * (6124774246900116277 : Int) = (129982919000000000 : Int) * 6124774246900116277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P05AtanReduced - ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P05AtanReduced * ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129982919000000000) (6124774246900116277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P05AtanRatio = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hInt35 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6124774246900116277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129982919000000000 : Int) * 6124774246900116277 = (129982919000000000 : Int) * 6124774246900116277 := rfl
  have hBridge38 : ((q11EdgeS000G018082P05AtanReduced - ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P05AtanReduced * ((q11EdgeS000G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P05AtanDown_exact : rdn q11EdgeS000G018082P05AtanRatio = q11EdgeS000G018082P05AtanDown := by
  have hBridge1 : q11EdgeS000G018082P05AtanRatio = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hInt2 : 0 < (6124774246900116277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23334367127 : Int) * 6124774246900116277 ≤ (129982919000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5603703237493573821 rfl
  have hInt4 : (129982919000000000 : Int) * 1099511627776 < ((23334367127 : Int)+1) * 6124774246900116277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521071009406542455 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P05AtanRatio) = N3.frac (23334367127) 1099511627776 := root129_rdn_cert (23334367127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23334367127 : Int) * 1099511627776 = (23334367127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P05AtanRatio) = q11EdgeS000G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P05AtanUp_exact : rup q11EdgeS000G018082P05AtanRatio = q11EdgeS000G018082P05AtanUp := by
  have hBridge1 : q11EdgeS000G018082P05AtanRatio = N3.frac (129982919000000000) (6124774246900116277) := rfl
  have hInt2 : 0 < (6124774246900116277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23334367128 : Int)-1) * 6124774246900116277 < (129982919000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603703237493573820 rfl
  have hInt4 : (129982919000000000 : Int) * 1099511627776 ≤ (23334367128 : Int) * 6124774246900116277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521071009406542456 rfl
  have hBridge5 : (rup q11EdgeS000G018082P05AtanRatio) = N3.frac (23334367128) 1099511627776 := root129_rup_cert (23334367128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P05AtanUp = N3.frac (2916795891) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23334367128 : Int) * 137438953472 = (2916795891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P05AtanRatio) = q11EdgeS000G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P05AtanH0 : Rat := ((8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G018082P05AtanH1 : Rat := ((2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G018082P05AtanH2 : Rat := ((1224031244235958474404733774956996101698851859928607203768928324222127679413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G018082P05AtanH3 : Rat := ((144637995425678404555738851266772465981342354624799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G018082P05AtanH4 : Rat := ((13293283581557962357660775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P05AtanP1 : Rat := ((544492689217618234129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082P05AtanP2 : Rat := ((296472288611433796000019261587424260388641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082P05AtanP3 : Rat := ((161426993704541439645331391917846459479489112044958937670128689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082P05AtanP4 : Rat := ((87895817914501297295153203944781535379287936116063153924897952921743903812361826881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082P05AtanP5 : Rat := ((47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082P05AtanP6 : Rat := ((26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082P05AtanH6_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 6 0 = q11EdgeS000G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P05AtanH5_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 5 1 = q11EdgeS000G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-544492689217618234129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH6)) = q11EdgeS000G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 5 0 q11EdgeS000G018082P05AtanH6 q11EdgeS000G018082P05AtanH5 q11EdgeS000G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f73fdd96f712482 : q11EdgeS000G018082P05AtanH4 = N3.frac (13293283581557962357660775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanH4_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 4 2 = q11EdgeS000G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH4 = N3.frac (13293283581557962357660775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f73fdd96f712482
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-544492689217618234129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-544492689217618234129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH5) = N3.frac (-544492689217618234129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-544492689217618234129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293283581557962357660775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH5)) = N3.frac (13293283581557962357660775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293283581557962357660775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293283581557962357660775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH5)) = q11EdgeS000G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 4 1 q11EdgeS000G018082P05AtanH5 q11EdgeS000G018082P05AtanH4 q11EdgeS000G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cde3a28d33bdcdbe : q11EdgeS000G018082P05AtanH3 = N3.frac (144637995425678404555738851266772465981342354624799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanH3_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 3 3 = q11EdgeS000G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH3 = N3.frac (144637995425678404555738851266772465981342354624799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cde3a28d33bdcdbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH4 = N3.frac (13293283581557962357660775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f73fdd96f712482
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-544492689217618234129 : Int) * (13293283581557962357660775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7238095725854906632278167448507566370709589975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH4) = N3.frac (-7238095725854906632278167448507566370709589975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7238095725854906632278167448507566370709589975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144637995425678404555738851266772465981342354624799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH4)) = N3.frac (144637995425678404555738851266772465981342354624799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144637995425678404555738851266772465981342354624799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144637995425678404555738851266772465981342354624799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH4)) = q11EdgeS000G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 3 2 q11EdgeS000G018082P05AtanH4 q11EdgeS000G018082P05AtanH3 q11EdgeS000G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82e6d347c61a77f7 : q11EdgeS000G018082P05AtanH2 = N3.frac (1224031244235958474404733774956996101698851859928607203768928324222127679413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanH2_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 2 4 = q11EdgeS000G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH2 = N3.frac (1224031244235958474404733774956996101698851859928607203768928324222127679413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e6d347c61a77f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH3 = N3.frac (144637995425678404555738851266772465981342354624799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cde3a28d33bdcdbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-544492689217618234129 : Int) * (144637995425678404555738851266772465981342354624799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-78754331092373199298278611569285953918896121239346841868954654731565071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH3) = N3.frac (-78754331092373199298278611569285953918896121239346841868954654731565071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-78754331092373199298278611569285953918896121239346841868954654731565071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224031244235958474404733774956996101698851859928607203768928324222127679413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH3)) = N3.frac (1224031244235958474404733774956996101698851859928607203768928324222127679413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224031244235958474404733774956996101698851859928607203768928324222127679413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224031244235958474404733774956996101698851859928607203768928324222127679413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH3)) = q11EdgeS000G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 2 3 q11EdgeS000G018082P05AtanH3 q11EdgeS000G018082P05AtanH2 q11EdgeS000G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_300b172a4d721b1c : q11EdgeS000G018082P05AtanH1 = N3.frac (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanH1_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 1 5 = q11EdgeS000G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH1 = N3.frac (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_300b172a4d721b1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH2 = N3.frac (1224031244235958474404733774956996101698851859928607203768928324222127679413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e6d347c61a77f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-544492689217618234129 : Int) * (1224031244235958474404733774956996101698851859928607203768928324222127679413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-666476063860424298110323160459186675321030891991219723109345473598632788740904914698029687286277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH2) = N3.frac (-666476063860424298110323160459186675321030891991219723109345473598632788740904914698029687286277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-666476063860424298110323160459186675321030891991219723109345473598632788740904914698029687286277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH2)) = N3.frac (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH2)) = q11EdgeS000G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 1 4 q11EdgeS000G018082P05AtanH2 q11EdgeS000G018082P05AtanH1 q11EdgeS000G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_45cd09d872aa034e : q11EdgeS000G018082P05AtanH0 = N3.frac (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanH0_exact : hsum (-q11EdgeS000G018082P05AtanDown ^ 2) 0 6 = q11EdgeS000G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge8 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (-544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P05AtanH0 = N3.frac (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45cd09d872aa034e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P05AtanH1 = N3.frac (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_300b172a4d721b1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-544492689217618234129 : Int) * (2466398550424790720868139747465373505690802692429942729565723711561065150487898930361823180724459003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1342935979403229689069510145024911676203552546451474075140403558791639744649168490552431054623961554239923866151715913387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH1) = N3.frac (-1342935979403229689069510145024911676203552546451474075140403558791639744649168490552431054623961554239923866151715913387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1342935979403229689069510145024911676203552546451474075140403558791639744649168490552431054623961554239923866151715913387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH1)) = N3.frac (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P05AtanDown ^ 2)) * q11EdgeS000G018082P05AtanH1)) = q11EdgeS000G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P05AtanDown ^ 2) 0 5 q11EdgeS000G018082P05AtanH1 q11EdgeS000G018082P05AtanH0 q11EdgeS000G018082P05AtanH1_exact hBridge33
theorem q11EdgeS000G018082P05AtanP0_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_283c9359640e7ff8 : q11EdgeS000G018082P05AtanP1 = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP1_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP1 = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_283c9359640e7ff8
  have hBridge2 : q11EdgeS000G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP0 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544492689217618234129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (544492689217618234129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP0 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 0 q11EdgeS000G018082P05AtanP0 q11EdgeS000G018082P05AtanP1 q11EdgeS000G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ea82681bde0e2cb : q11EdgeS000G018082P05AtanP2 = N3.frac (296472288611433796000019261587424260388641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP2_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP2 = N3.frac (296472288611433796000019261587424260388641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ea82681bde0e2cb
  have hBridge2 : q11EdgeS000G018082P05AtanP1 = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_283c9359640e7ff8
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544492689217618234129 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (296472288611433796000019261587424260388641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP1 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (296472288611433796000019261587424260388641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296472288611433796000019261587424260388641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (296472288611433796000019261587424260388641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP1 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 1 q11EdgeS000G018082P05AtanP1 q11EdgeS000G018082P05AtanP2 q11EdgeS000G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb757a5356b5098f : q11EdgeS000G018082P05AtanP3 = N3.frac (161426993704541439645331391917846459479489112044958937670128689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP3_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP3 = N3.frac (161426993704541439645331391917846459479489112044958937670128689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb757a5356b5098f
  have hBridge2 : q11EdgeS000G018082P05AtanP2 = N3.frac (296472288611433796000019261587424260388641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ea82681bde0e2cb
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296472288611433796000019261587424260388641 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (161426993704541439645331391917846459479489112044958937670128689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP2 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (161426993704541439645331391917846459479489112044958937670128689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161426993704541439645331391917846459479489112044958937670128689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (161426993704541439645331391917846459479489112044958937670128689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP2 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 2 q11EdgeS000G018082P05AtanP2 q11EdgeS000G018082P05AtanP3 q11EdgeS000G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2361309d5c28134 : q11EdgeS000G018082P05AtanP4 = N3.frac (87895817914501297295153203944781535379287936116063153924897952921743903812361826881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP4_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP4 = N3.frac (87895817914501297295153203944781535379287936116063153924897952921743903812361826881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2361309d5c28134
  have hBridge2 : q11EdgeS000G018082P05AtanP3 = N3.frac (161426993704541439645331391917846459479489112044958937670128689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb757a5356b5098f
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161426993704541439645331391917846459479489112044958937670128689 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (87895817914501297295153203944781535379287936116063153924897952921743903812361826881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP3 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (87895817914501297295153203944781535379287936116063153924897952921743903812361826881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87895817914501297295153203944781535379287936116063153924897952921743903812361826881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (87895817914501297295153203944781535379287936116063153924897952921743903812361826881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP3 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 3 q11EdgeS000G018082P05AtanP3 q11EdgeS000G018082P05AtanP4 q11EdgeS000G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_420fe2b09f937ba8 : q11EdgeS000G018082P05AtanP5 = N3.frac (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP5_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP5 = N3.frac (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_420fe2b09f937ba8
  have hBridge2 : q11EdgeS000G018082P05AtanP4 = N3.frac (87895817914501297295153203944781535379287936116063153924897952921743903812361826881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2361309d5c28134
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87895817914501297295153203944781535379287936116063153924897952921743903812361826881 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP4 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP4 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 4 q11EdgeS000G018082P05AtanP4 q11EdgeS000G018082P05AtanP5 q11EdgeS000G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c42f5dd51668e4da : q11EdgeS000G018082P05AtanP6 = N3.frac (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanP6_exact : (q11EdgeS000G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P05AtanP6 = N3.frac (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c42f5dd51668e4da
  have hBridge2 : q11EdgeS000G018082P05AtanP5 = N3.frac (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_420fe2b09f937ba8
  have hBridge3 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23334367127 : Int) * (23334367127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (544492689217618234129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P05AtanDown ^ 2) = (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanDown) := pow_two q11EdgeS000G018082P05AtanDown
  have hBridge10 : (q11EdgeS000G018082P05AtanDown ^ 2) = N3.frac (544492689217618234129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47858630267248916140104290501910390069197077795021421673399216785534352757507127034205184735651623821649 : Int) * (544492689217618234129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P05AtanP5 * (q11EdgeS000G018082P05AtanDown ^ 2)) = N3.frac (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P05AtanP5 * (q11EdgeS000G018082P05AtanDown ^ 2)) = q11EdgeS000G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P05AtanDown ^ 2) 5 q11EdgeS000G018082P05AtanP5 q11EdgeS000G018082P05AtanP6 q11EdgeS000G018082P05AtanP5_exact hBridge19
def q11EdgeS000G018082P05AtanSeries : QI := ⟨((3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Rat) / (45045 * 2 ^ 520)), ((3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P05AtanShifted : QI := ⟨((3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Rat) / (45045 * 2 ^ 520)), ((3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P05AtanPositive : QI := ⟨((4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G018082P05AtanValue : QI := ⟨((851888980661 : Rat) / 549755813888), ((425944490331 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3971fb4e390825e2 : q11EdgeS000G018082P05AtanSeries.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e22cf33ecc05323c : q11EdgeS000G018082P05AtanSeries.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanSeries_exact : atser q11EdgeS000G018082P05AtanRatio = q11EdgeS000G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P05AtanRatio q11EdgeS000G018082P05AtanDown q11EdgeS000G018082P05AtanUp q11EdgeS000G018082P05AtanH0 q11EdgeS000G018082P05AtanP6 q11EdgeS000G018082P05AtanSeries
    q11EdgeS000G018082P05AtanDown_exact q11EdgeS000G018082P05AtanUp_exact q11EdgeS000G018082P05AtanH0_exact q11EdgeS000G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05AtanDown = N3.frac (23334367127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P05AtanUp = N3.frac (2916795891) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G018082P05AtanH0 = N3.frac (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45cd09d872aa034e
  have hBridge7 : q11EdgeS000G018082P05AtanP6 = N3.frac (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c42f5dd51668e4da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23334367127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23334367127 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23334367127 : Int) * (8946152891591735033468690420845411232876227019606807997883094266854552370543705570901168718061053624371164567019418348634453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (208752815946674176669866054539914959421223573426102285011203960449533032525514966390402999100604580871510708519365103885036405422826531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) = N3.frac (208752815946674176669866054539914959421223573426102285011203960449533032525514966390402999100604580871510708519365103885036405422826531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23334367127 : Int) * (26058674296486061588052306349121050382738179147409650886191618130341761764529262094274638747772516105094852470359645820858721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) = N3.frac (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat)) = N3.frac (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((208752815946674176669866054539914959421223573426102285011203960449533032525514966390402999100604580871510708519365103885036405422826531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) - ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat))) = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((208752815946674176669866054539914959421223573426102285011203960449533032525514966390402999100604580871510708519365103885036405422826531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (608062672877124207133945153229463623394676535745152644841296112323584006993497128042209305305823444276803402701274861309608670213664567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3280766698497533834417727476526018475285068050388444465009220274636897253886441357589445545565862778787298218624491017041626539068764535626834332728199798345583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) + ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat))) = N3.frac (3280766698497533834417727476526018475285068050388444465009220274636897253886441357589445545565862778787298218624491017041626539068764535626834332728199798345583) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2916795891 : Int) * 1099511627776 - (23334367127 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082P05AtanUp - q11EdgeS000G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3280766698497533834417727476526018475285068050388444465009220274636897253886441357589445545565862778787298218624491017041626539068764535626834332728199798345583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) + ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P05AtanUp - q11EdgeS000G018082P05AtanDown)) = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P05AtanSeries.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3971fb4e390825e2
  have hBridge52 : q11EdgeS000G018082P05AtanSeries.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22cf33ecc05323c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) - ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat))) = q11EdgeS000G018082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanH0) + ((q11EdgeS000G018082P05AtanDown * q11EdgeS000G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P05AtanUp - q11EdgeS000G018082P05AtanDown)) = q11EdgeS000G018082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b63f2ab6acf23a82 : q11EdgeS000G018082P05AtanShifted.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d42484924fa0ac4d : q11EdgeS000G018082P05AtanShifted.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanShifted_exact : atanS q11EdgeS000G018082P05AtanReduced = q11EdgeS000G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P05AtanReduced q11EdgeS000G018082P05AtanRatio q11EdgeS000G018082P05AtanIndex q11EdgeS000G018082P05AtanSeries q11EdgeS000G018082P05AtanShifted
    q11EdgeS000G018082P05AtanIndex_exact q11EdgeS000G018082P05AtanRatio_exact q11EdgeS000G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05AtanSeries.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3971fb4e390825e2
  have hBridge5 : q11EdgeS000G018082P05AtanSeries.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e22cf33ecc05323c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P05AtanSeries.lo) = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P05AtanSeries.hi) = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P05AtanShifted.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63f2ab6acf23a82
  have hBridge17 : q11EdgeS000G018082P05AtanShifted.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42484924fa0ac4d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P05AtanSeries.lo) = q11EdgeS000G018082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P05AtanSeries.hi) = q11EdgeS000G018082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25c69000707e7611 : q11EdgeS000G018082P05AtanPositive.lo = N3.frac (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ace7e7268cb13418 : q11EdgeS000G018082P05AtanPositive.hi = N3.frac (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P05AtanPositive_exact : atanP q11EdgeS000G018082P05AtanMagnitude = q11EdgeS000G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P05AtanMagnitude q11EdgeS000G018082P05AtanReduced q11EdgeS000G018082P05AtanShifted q11EdgeS000G018082P05AtanPositive
    q11EdgeS000G018082P05AtanReduced_exact q11EdgeS000G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05AtanMagnitude = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt7 : (1 : Int) * 129982919000000000 < (6124774246900116277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5994791327900116276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P05AtanShifted.lo = N3.frac (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63f2ab6acf23a82
  have hBridge24 : q11EdgeS000G018082P05AtanShifted.hi = N3.frac (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d42484924fa0ac4d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3280766698638152997866711346588602522501101226630890068345563900127347979132766227564581887924181967199793214465385421153990300397089989691307873539821639323503 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P05AtanShifted.hi) = N3.frac (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3280766698497533834413513602202980004529629810476564282099095166244183346057691175531043108397397843689965708138721660572788291488044700837958744643619102896273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P05AtanShifted.lo) = N3.frac (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P05AtanPositive.lo = N3.frac (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25c69000707e7611
  have hBridge46 : q11EdgeS000G018082P05AtanPositive.hi = N3.frac (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace7e7268cb13418
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P05AtanShifted.hi) = q11EdgeS000G018082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P05AtanShifted.lo) = q11EdgeS000G018082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P05AtanValue_exact : atanI q11EdgeS000G018082P05AtanArgument = q11EdgeS000G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P05AtanArgument q11EdgeS000G018082P05AtanMagnitude q11EdgeS000G018082P05AtanPositive q11EdgeS000G018082P05AtanValue
    q11EdgeS000G018082P05AtanMagnitude_exact q11EdgeS000G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05AtanArgument = N3.frac (6124774246900116277) (129982919000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129982919000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129982918999999999 rfl
  have hInt7 : (0 : Int) * 129982919000000000 ≤ (6124774246900116277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6124774246900116277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P05AtanPositive.lo = N3.frac (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25c69000707e7611
  have hBridge10 : q11EdgeS000G018082P05AtanPositive.hi = N3.frac (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace7e7268cb13418
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703777961322 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1446007335822508020979115406623480018498998973684398854474476182809812895923879107311629179535098167819666228885900069453426921231804976409207245231786440640112748749737951232 rfl
  have hInt13 : (4569698936919856782733281024412866172814011920859984362703167505447450906210537166086056404385173584509375442133137944070606513937033661404508296480611034343309124601946780557 : Int) * 1099511627776 < ((1703777961322 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1502990262831126189715767191248504057732973845595798214371021010707994041257092199182708846641308887357567584844618798518776905190383174192536425273482397759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P05AtanPositive.lo) = N3.frac (1703777961322) 1099511627776 := root129_rdn_cert (1703777961322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703777961324 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1446007352123165120638065641936624741872996693810586303147230534160486695429324892146608624709203874566169096284725748916400448569398456994332249820211177145878453218101428223 rfl
  have hInt17 : (4569698936922538880439622954246985603441832331014153048233376532101132711124830628235315413961344556678860138595018662524082137826491715507960111680841072547093561643437968499 : Int) * 1099511627776 ≤ (1703777961324 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1502990246530469090056816955935359334358976125469610765698266659357320241751646414347729401467203180611064717445793119055803377852789693607411420685057661254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G018082P05AtanPositive.hi) = N3.frac (1703777961324) 1099511627776 := root129_rup_cert (1703777961324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P05AtanValue.lo = N3.frac (851888980661) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G018082P05AtanValue.hi = N3.frac (425944490331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703777961322 : Int) * 549755813888 = (851888980661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P05AtanPositive.lo) = q11EdgeS000G018082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703777961324 : Int) * 274877906944 = (425944490331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P05AtanPositive.hi) = q11EdgeS000G018082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P05 : EV := ⟨⟨((-910697387491 : Rat) / 1099511627776), ((-28459293359 : Rat) / 34359738368)⟩, ⟨((936940784191 : Rat) / 2199023255552), ((936940784193 : Rat) / 2199023255552)⟩, ⟨((851888980661 : Rat) / 549755813888), ((425944490331 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G018082P05AtU_exact : edge q11EdgeS000G018082P05U q11EdgeS000G018082Y = q11EdgeS000G018082P05 := by
  refine q11Edge082_exact q11EdgeS000G018082P05U q11EdgeS000G018082Y q11EdgeS000G018082P05LogArgument q11EdgeS000G018082P05AtanArgument q11EdgeS000G018082P05LogValue q11EdgeS000G018082P05AtanValue q11EdgeS000G018082P05
    q11EdgeS000G018082P05LogArgument_exact q11EdgeS000G018082P05AtanArgument_exact q11EdgeS000G018082P05LogValue_exact q11EdgeS000G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P05U = N3.frac (6124774246900116277) (4000805455618302500) := rfl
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
  have hInt18 : (0 : Int) * 4000805455618302500 ≤ (6124774246900116277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6124774246900116277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P05LogValue.lo = N3.frac (936940784191) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082P05LogValue.hi = N3.frac (936940784193) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936940784191 : Int) * (2199023255552 : Int) = (936940784191 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) = N3.frac (936940784191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936940784193 : Int) * (2199023255552 : Int) = (936940784193 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) = N3.frac (936940784193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P05AtanValue.lo = N3.frac (851888980661) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G018082P05AtanValue.hi = N3.frac (425944490331) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936940784191 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262082471361 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262082471361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6124774246900116277 : Int) * (-1262082471361 : Int) * (8797864237843962212625940480000 : Int) = (-7729970218055906344194422442997 : Int) * 4000805455618302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (-7729970218055906344194422442997) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (851888980661 : Int) * (6873331435815595478614016 : Int) = (346034426157035404559375 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.lo) = N3.frac (346034426157035404559375) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7729970218055906344194422442997 : Int) * 6873331435815595478614016 + (346034426157035404559375 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-7287046152574901026358422442997 : Int) * 8797864237843962212625940480000 * 6873331435815595478614016 := rfl
  have hBridge57 : ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.lo)) = N3.frac (-7287046152574901026358422442997) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936940784193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262082471359 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262082471359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4000805455618302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6124774246900116277 : Int) * (-1262082471359 : Int) * (8797864237843962212625940480000 : Int) = (-7729970218043656795700622210443 : Int) * 4000805455618302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (-7729970218043656795700622210443) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3436665717907797739307008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (425944490331 : Int) * (3436665717907797739307008 : Int) = (173017213078720800590625 : Int) * 1600322182247321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.hi) = N3.frac (173017213078720800590625) (3436665717907797739307008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3436665717907797739307008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7729970218043656795700622210443 : Int) * 3436665717907797739307008 + (173017213078720800590625 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-7287046152562131546188622210443 : Int) * 8797864237843962212625940480000 * 3436665717907797739307008 := rfl
  have hBridge77 : ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.hi)) = N3.frac (-7287046152562131546188622210443) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-910697387491 : Int) * 8797864237843962212625940480000 ≤ (-7287046152574901026358422442997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8526760293125708045780493795328 rfl
  have hInt80 : (-7287046152574901026358422442997 : Int) * 1099511627776 < ((-910697387491 : Int)+1) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271103944718254166845446684671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.lo))) = N3.frac (-910697387491) 1099511627776 := root129_rdn_cert (-910697387491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-910697387488 : Int)-1) * 8797864237843962212625940480000 < (-7287046152562131546188622210443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971223744788190192720498655231 rfl
  have hInt84 : (-7287046152562131546188622210443 : Int) * 1099511627776 ≤ (-910697387488 : Int) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3826640493055772019905441824768 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.hi))) = N3.frac (-910697387488) 1099511627776 := root129_rup_cert (-910697387488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P05.g.lo = N3.frac (-910697387491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-910697387491 : Int) * 1099511627776 = (-910697387491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.lo))) = q11EdgeS000G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P05.g.hi = N3.frac (-28459293359) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-910697387488 : Int) * 34359738368 = (-28459293359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P05AtanValue.hi))) = q11EdgeS000G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P05.l.lo = N3.frac (936940784191) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936940784191 : Int) * 2199023255552 = (936940784191 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.lo) = q11EdgeS000G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P05.l.hi = N3.frac (936940784193) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936940784193 : Int) * 2199023255552 = (936940784193 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P05LogValue.hi) = q11EdgeS000G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P05.a.lo = N3.frac (851888980661) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851888980661 : Int) * 549755813888 = (851888980661 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G018082P05AtanValue.lo = q11EdgeS000G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P05.a.hi = N3.frac (425944490331) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425944490331 : Int) * 274877906944 = (425944490331 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G018082P05AtanValue.hi = q11EdgeS000G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P05_exact : edge (q11EdgeS000G018082X - pinnedEdge 5) q11EdgeS000G018082Y = q11EdgeS000G018082P05 := by
  rw [q11EdgeS000G018082P05U_exact]
  exact q11EdgeS000G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
