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
def q11EdgeS000G018082F02U : Rat := ((39254985319223774429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082F02LogArgument : Rat := ((1541021454649401097855375290697074276041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082F02AtanArgument : Rat := ((39254985319223774429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082F02U_exact : q11EdgeS000G018082X + frequencyEdge 2 = q11EdgeS000G018082F02U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 2 + (5 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (39254985319223774429 : Int) * 8001610911236605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G018082X + frequencyEdge 2) = N3.frac (39254985319223774429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082F02U = N3.frac (39254985319223774429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39254985319223774429 : Int) * 8001610911236605000 = (39254985319223774429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X + frequencyEdge 2) = q11EdgeS000G018082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082F02LogArgument_exact : q11EdgeS000G018082F02U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082F02LogArgument := by
  have hBridge1 : q11EdgeS000G018082F02U = N3.frac (39254985319223774429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39254985319223774429 : Int) * (39254985319223774429 : Int) * (64025777174820692220250291926025000000 : Int) = (1540953872412474055611375290697074276041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082F02U * q11EdgeS000G018082F02U) = N3.frac (1540953872412474055611375290697074276041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02U ^ 2) = (q11EdgeS000G018082F02U * q11EdgeS000G018082F02U) := pow_two q11EdgeS000G018082F02U
  have hBridge8 : (q11EdgeS000G018082F02U ^ 2) = N3.frac (1540953872412474055611375290697074276041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1540953872412474055611375290697074276041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082F02U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082F02LogArgument = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 = (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082F02U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082F02AtanArgument_exact : q11EdgeS000G018082F02U / q11EdgeS000G018082Y = q11EdgeS000G018082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G018082F02U = N3.frac (39254985319223774429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39254985319223774429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (39254985319223774429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082F02U / q11EdgeS000G018082Y) = N3.frac (39254985319223774429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082F02AtanArgument = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39254985319223774429 : Int) * 259965838000000000 = (39254985319223774429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082F02U / q11EdgeS000G018082Y) = q11EdgeS000G018082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082F02LogK : Int := 5
def q11EdgeS000G018082F02LogDown : Rat := ((826996505745 : Rat) / 1099511627776)
def q11EdgeS000G018082F02LogUp : Rat := ((413498252873 : Rat) / 549755813888)
def q11EdgeS000G018082F02LogY : Rat := ((-272515122031 : Rat) / 1926508133521)
theorem q11EdgeS000G018082F02LogK_exact : logRed q11EdgeS000G018082F02LogArgument = q11EdgeS000G018082F02LogK := by
  have hBridge1 : q11EdgeS000G018082F02LogArgument = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7543017160547902978190598161188898439 : Int) * 1541021454649401097855375290697074276041 + (181551115661650350545148578371626721768 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082F02LogArgument.num = (1541021454649401097855375290697074276041 : Int) ∧ q11EdgeS000G018082F02LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (-7543017160547902978190598161188898439) (181551115661650350545148578371626721768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1541021454649401097855375290697074276041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1541021454649401097855375290697074276041 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1541021454649401097855375290697074276041 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1541021454649401097855375290697074276041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082F02LogArgument / pow2z (5 : Int)) = N3.frac (1541021454649401097855375290697074276041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1541021454649401097855375290697074276041 : Int) * 3 ≤ (4 : Int) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3572235114428845310625911494439977171877 rfl
  have hBridge42 : (q11EdgeS000G018082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2048824869594262151048009341632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048824869594262151048009341632799999999 rfl
  have hInt45 : (2 : Int) * 2048824869594262151048009341632800000000 ≤ (1541021454649401097855375290697074276041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525414624759678991470107188825622828123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G018082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1541021454649401097855375290697074276041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G018082F02LogDown_exact : rdn (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK) = q11EdgeS000G018082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogArgument = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2048824869594262151048009341632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541021454649401097855375290697074276041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK) = N3.frac (1541021454649401097855375290697074276041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2048824869594262151048009341632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826996505745 : Int) * 2048824869594262151048009341632800000000 ≤ (1541021454649401097855375290697074276041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1392269668274033237265774090180666914816 rfl
  have hInt18 : (1541021454649401097855375290697074276041 : Int) * 1099511627776 < ((826996505745 : Int)+1) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656555201320228913782235251452133085183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK)) = N3.frac (826996505745) 1099511627776 := root129_rdn_cert (826996505745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F02LogDown = N3.frac (826996505745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826996505745 : Int) * 1099511627776 = (826996505745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK)) = q11EdgeS000G018082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F02LogUp_exact : rup (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK) = q11EdgeS000G018082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G018082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogArgument = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2048824869594262151048009341632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541021454649401097855375290697074276041 : Int) * 1 * (2048824869594262151048009341632800000000 : Int) = (1541021454649401097855375290697074276041 : Int) * 64025777174820692220250291926025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK) = N3.frac (1541021454649401097855375290697074276041) (2048824869594262151048009341632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2048824869594262151048009341632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826996505746 : Int)-1) * 2048824869594262151048009341632800000000 < (1541021454649401097855375290697074276041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1392269668274033237265774090180666914815 rfl
  have hInt18 : (1541021454649401097855375290697074276041 : Int) * 1099511627776 ≤ (826996505746 : Int) * 2048824869594262151048009341632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656555201320228913782235251452133085184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK)) = N3.frac (826996505746) 1099511627776 := root129_rup_cert (826996505746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F02LogUp = N3.frac (413498252873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826996505746 : Int) * 549755813888 = (413498252873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082F02LogArgument / pow2z q11EdgeS000G018082F02LogK)) = q11EdgeS000G018082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F02LogY_exact : logCoordinate q11EdgeS000G018082F02LogDown = q11EdgeS000G018082F02LogY := by
  have hBridge1 : q11EdgeS000G018082F02LogDown = N3.frac (826996505745) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826996505745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272515122031 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082F02LogDown - (1 : Rat)) = N3.frac (-272515122031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826996505745 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926508133521 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082F02LogDown + (1 : Rat)) = N3.frac (1926508133521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272515122031 : Int) * 1099511627776 * (1926508133521 : Int) = (-272515122031 : Int) * 1099511627776 * (1926508133521 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082F02LogDown - (1 : Rat)) / (q11EdgeS000G018082F02LogDown + (1 : Rat))) = N3.frac (-272515122031) (1926508133521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082F02LogDown = ((q11EdgeS000G018082F02LogDown - (1 : Rat)) / (q11EdgeS000G018082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082F02LogDown = N3.frac (-272515122031) (1926508133521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt23 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272515122031 : Int) * 1926508133521 = (-272515122031 : Int) * 1926508133521 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082F02LogDown = q11EdgeS000G018082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082F02LogH0 : Rat := ((2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828 : Rat) / 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465)
def q11EdgeS000G018082F02LogH1 : Rat := ((221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683 : Rat) / 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865)
def q11EdgeS000G018082F02LogH2 : Rat := ((35943334676639642815958214720696332281048411654331542101924615115956937591648 : Rat) / 177144764103867261462677089886426498656991417759371635957683887488356825324265)
def q11EdgeS000G018082F02LogH3 : Rat := ((1385269982585269796099904968407313328549988744275119 : Rat) / 9545894322435355771743240926618047534808994950457333)
def q11EdgeS000G018082F02LogH4 : Rat := ((41494149899368376196516500 : Rat) / 367431925263734149221886659)
def q11EdgeS000G018082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F02LogP1 : Rat := ((74264491735570821564961 : Rat) / 3711433588522567163857441)
def q11EdgeS000G018082F02LogP2 : Rat := ((5515214732742666857011737737453694525142931521 : Rat) / 13774739282013500392125888782998625591354971068481)
def q11EdgeS000G018082F02LogP3 : Rat := ((409584618939666220189246756464133604358931406887088804868024476035681 : Rat) / 51124030044406136064264672405895093407501130666485320622708192637332417121)
def q11EdgeS000G018082F02LogP4 : Rat := ((30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441 : Rat) / 189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361)
def q11EdgeS000G018082F02LogP5 : Rat := ((2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801 : Rat) / 704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201)
def q11EdgeS000G018082F02LogP6 : Rat := ((167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761 : Rat) / 2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641)
theorem q11EdgeS000G018082F02LogH6_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 6 0 = q11EdgeS000G018082F02LogH6 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082F02LogH5_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 5 1 = q11EdgeS000G018082F02LogH5 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3711433588522567163857441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH6)) = q11EdgeS000G018082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 5 0 q11EdgeS000G018082F02LogH6 q11EdgeS000G018082F02LogH5 q11EdgeS000G018082F02LogH6_exact hBridge32
theorem q11EdgeS000G018082F02LogH4_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 4 2 = q11EdgeS000G018082F02LogH4 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH4 = N3.frac (41494149899368376196516500) (367431925263734149221886659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40825769473748238802431851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (1 : Int) * (40825769473748238802431851 : Int) = (74264491735570821564961 : Int) * 3711433588522567163857441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH5) = N3.frac (74264491735570821564961) (40825769473748238802431851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40825769473748238802431851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367431925263734149221886659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40825769473748238802431851 + (74264491735570821564961 : Int) * 9) * (367431925263734149221886659 : Int) = (41494149899368376196516500 : Int) * 9 * 40825769473748238802431851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH5)) = N3.frac (41494149899368376196516500) (367431925263734149221886659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367431925263734149221886659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367431925263734149221886659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41494149899368376196516500 : Int) * 367431925263734149221886659 = (41494149899368376196516500 : Int) * 367431925263734149221886659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH5)) = q11EdgeS000G018082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 4 1 q11EdgeS000G018082F02LogH5 q11EdgeS000G018082F02LogH4 q11EdgeS000G018082F02LogH5_exact hBridge32
theorem q11EdgeS000G018082F02LogH3_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 3 3 = q11EdgeS000G018082F02LogH3 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH3 = N3.frac (1385269982585269796099904968407313328549988744275119) (9545894322435355771743240926618047534808994950457333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH4 = N3.frac (41494149899368376196516500) (367431925263734149221886659) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367431925263734149221886659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363699188919336538820462989516863933544142135779619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (41494149899368376196516500 : Int) * (1363699188919336538820462989516863933544142135779619 : Int) = (3081541952276179611348854127207056429406658356500 : Int) * 3711433588522567163857441 * 367431925263734149221886659 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH4) = N3.frac (3081541952276179611348854127207056429406658356500) (1363699188919336538820462989516863933544142135779619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363699188919336538820462989516863933544142135779619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9545894322435355771743240926618047534808994950457333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363699188919336538820462989516863933544142135779619 + (3081541952276179611348854127207056429406658356500 : Int) * 7) * (9545894322435355771743240926618047534808994950457333 : Int) = (1385269982585269796099904968407313328549988744275119 : Int) * 7 * 1363699188919336538820462989516863933544142135779619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH4)) = N3.frac (1385269982585269796099904968407313328549988744275119) (9545894322435355771743240926618047534808994950457333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9545894322435355771743240926618047534808994950457333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9545894322435355771743240926618047534808994950457333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1385269982585269796099904968407313328549988744275119 : Int) * 9545894322435355771743240926618047534808994950457333 = (1385269982585269796099904968407313328549988744275119 : Int) * 9545894322435355771743240926618047534808994950457333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH4)) = q11EdgeS000G018082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 3 2 q11EdgeS000G018082F02LogH4 q11EdgeS000G018082F02LogH3 q11EdgeS000G018082F02LogH4_exact hBridge32
theorem q11EdgeS000G018082F02LogH2_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 2 4 = q11EdgeS000G018082F02LogH2 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH2 = N3.frac (35943334676639642815958214720696332281048411654331542101924615115956937591648) (177144764103867261462677089886426498656991417759371635957683887488356825324265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH3 = N3.frac (1385269982585269796099904968407313328549988744275119) (9545894322435355771743240926618047534808994950457333) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9545894322435355771743240926618047534808994950457333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35428952820773452292535417977285299731398283551874327191536777497671365064853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (1385269982585269796099904968407313328549988744275119 : Int) * (35428952820773452292535417977285299731398283551874327191536777497671365064853 : Int) = (102876371173238104684559348682206509930025620491442982077567523657114505359 : Int) * 3711433588522567163857441 * 9545894322435355771743240926618047534808994950457333 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH3) = N3.frac (102876371173238104684559348682206509930025620491442982077567523657114505359) (35428952820773452292535417977285299731398283551874327191536777497671365064853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35428952820773452292535417977285299731398283551874327191536777497671365064853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177144764103867261462677089886426498656991417759371635957683887488356825324265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35428952820773452292535417977285299731398283551874327191536777497671365064853 + (102876371173238104684559348682206509930025620491442982077567523657114505359 : Int) * 5) * (177144764103867261462677089886426498656991417759371635957683887488356825324265 : Int) = (35943334676639642815958214720696332281048411654331542101924615115956937591648 : Int) * 5 * 35428952820773452292535417977285299731398283551874327191536777497671365064853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH3)) = N3.frac (35943334676639642815958214720696332281048411654331542101924615115956937591648) (177144764103867261462677089886426498656991417759371635957683887488356825324265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177144764103867261462677089886426498656991417759371635957683887488356825324265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177144764103867261462677089886426498656991417759371635957683887488356825324265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35943334676639642815958214720696332281048411654331542101924615115956937591648 : Int) * 177144764103867261462677089886426498656991417759371635957683887488356825324265 = (35943334676639642815958214720696332281048411654331542101924615115956937591648 : Int) * 177144764103867261462677089886426498656991417759371635957683887488356825324265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH3)) = q11EdgeS000G018082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 2 3 q11EdgeS000G018082F02LogH3 q11EdgeS000G018082F02LogH2 q11EdgeS000G018082F02LogH3_exact hBridge32
theorem q11EdgeS000G018082F02LogH1_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 1 5 = q11EdgeS000G018082F02LogH1 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH1 = N3.frac (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683) (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH2 = N3.frac (35943334676639642815958214720696332281048411654331542101924615115956937591648) (177144764103867261462677089886426498656991417759371635957683887488356825324265) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177144764103867261462677089886426498656991417759371635957683887488356825324265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (35943334676639642815958214720696332281048411654331542101924615115956937591648 : Int) * (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) = (2669313481042160882029117383031365431162385012346303402600513988709005126561391836628429521723045728 : Int) * 3711433588522567163857441 * 177144764103867261462677089886426498656991417759371635957683887488356825324265 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH2) = N3.frac (2669313481042160882029117383031365431162385012346303402600513988709005126561391836628429521723045728) (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 + (2669313481042160882029117383031365431162385012346303402600513988709005126561391836628429521723045728 : Int) * 3) * (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) = (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683 : Int) * 3 * 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH2)) = N3.frac (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683) (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683 : Int) * 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 = (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683 : Int) * 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH2)) = q11EdgeS000G018082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 1 4 q11EdgeS000G018082F02LogH2 q11EdgeS000G018082F02LogH1 q11EdgeS000G018082F02LogH2_exact hBridge32
theorem q11EdgeS000G018082F02LogH0_exact : hsum (q11EdgeS000G018082F02LogY ^ 2) 0 6 = q11EdgeS000G018082F02LogH0 := by
  have hBridge1 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt2 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge6 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge8 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F02LogH0 = N3.frac (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828) (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F02LogH1 = N3.frac (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683) (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865) := rfl
  have hInt19 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74264491735570821564961 : Int) * (221822989323042064834066149260262318161715729392475080134823366458972175953334846611999056446075747683 : Int) * (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) = (16473571557340672014836545753607841755158416127829410425194674795096969134596822356381534728517307027149303233204558229735363 : Int) * 3711433588522567163857441 * 657461027525999711856111095631692858191660033140386330196668557410789512480320364326111880773058105865 := rfl
  have hBridge23 : ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH1) = N3.frac (16473571557340672014836545753607841755158416127829410425194674795096969134596822356381534728517307027149303233204558229735363) (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 + (16473571557340672014836545753607841755158416127829410425194674795096969134596822356381534728517307027149303233204558229735363 : Int) * 1) * (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) = (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828 : Int) * 1 * 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH1)) = N3.frac (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828) (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828 : Int) * 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 = (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828 : Int) * 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F02LogY ^ 2) * q11EdgeS000G018082F02LogH1)) = q11EdgeS000G018082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 0 5 q11EdgeS000G018082F02LogH1 q11EdgeS000G018082F02LogH0 q11EdgeS000G018082F02LogH1_exact hBridge32
theorem q11EdgeS000G018082F02LogP0_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F02LogP0 := by
  have hBridge1 : q11EdgeS000G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082F02LogP1_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F02LogP1 := by
  have hBridge1 : q11EdgeS000G018082F02LogP1 = N3.frac (74264491735570821564961) (3711433588522567163857441) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74264491735570821564961 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP0 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74264491735570821564961 : Int) * 3711433588522567163857441 = (74264491735570821564961 : Int) * 3711433588522567163857441 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP0 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 0 q11EdgeS000G018082F02LogP0 q11EdgeS000G018082F02LogP1 q11EdgeS000G018082F02LogP0_exact hBridge19
theorem q11EdgeS000G018082F02LogP2_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F02LogP2 := by
  have hBridge1 : q11EdgeS000G018082F02LogP2 = N3.frac (5515214732742666857011737737453694525142931521) (13774739282013500392125888782998625591354971068481) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP1 = N3.frac (74264491735570821564961) (3711433588522567163857441) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13774739282013500392125888782998625591354971068481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74264491735570821564961 : Int) * (74264491735570821564961 : Int) * (13774739282013500392125888782998625591354971068481 : Int) = (5515214732742666857011737737453694525142931521 : Int) * 3711433588522567163857441 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP1 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (5515214732742666857011737737453694525142931521) (13774739282013500392125888782998625591354971068481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13774739282013500392125888782998625591354971068481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13774739282013500392125888782998625591354971068481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5515214732742666857011737737453694525142931521 : Int) * 13774739282013500392125888782998625591354971068481 = (5515214732742666857011737737453694525142931521 : Int) * 13774739282013500392125888782998625591354971068481 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP1 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 1 q11EdgeS000G018082F02LogP1 q11EdgeS000G018082F02LogP2 q11EdgeS000G018082F02LogP1_exact hBridge19
theorem q11EdgeS000G018082F02LogP3_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F02LogP3 := by
  have hBridge1 : q11EdgeS000G018082F02LogP3 = N3.frac (409584618939666220189246756464133604358931406887088804868024476035681) (51124030044406136064264672405895093407501130666485320622708192637332417121) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP2 = N3.frac (5515214732742666857011737737453694525142931521) (13774739282013500392125888782998625591354971068481) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (13774739282013500392125888782998625591354971068481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51124030044406136064264672405895093407501130666485320622708192637332417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5515214732742666857011737737453694525142931521 : Int) * (74264491735570821564961 : Int) * (51124030044406136064264672405895093407501130666485320622708192637332417121 : Int) = (409584618939666220189246756464133604358931406887088804868024476035681 : Int) * 13774739282013500392125888782998625591354971068481 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP2 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (409584618939666220189246756464133604358931406887088804868024476035681) (51124030044406136064264672405895093407501130666485320622708192637332417121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51124030044406136064264672405895093407501130666485320622708192637332417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51124030044406136064264672405895093407501130666485320622708192637332417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409584618939666220189246756464133604358931406887088804868024476035681 : Int) * 51124030044406136064264672405895093407501130666485320622708192637332417121 = (409584618939666220189246756464133604358931406887088804868024476035681 : Int) * 51124030044406136064264672405895093407501130666485320622708192637332417121 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP2 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 2 q11EdgeS000G018082F02LogP2 q11EdgeS000G018082F02LogP3 q11EdgeS000G018082F02LogP2_exact hBridge19
theorem q11EdgeS000G018082F02LogP4_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F02LogP4 := by
  have hBridge1 : q11EdgeS000G018082F02LogP4 = N3.frac (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441) (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP3 = N3.frac (409584618939666220189246756464133604358931406887088804868024476035681) (51124030044406136064264672405895093407501130666485320622708192637332417121) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (51124030044406136064264672405895093407501130666485320622708192637332417121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409584618939666220189246756464133604358931406887088804868024476035681 : Int) * (74264491735570821564961 : Int) * (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 : Int) = (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441 : Int) * 51124030044406136064264672405895093407501130666485320622708192637332417121 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP3 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441) (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441 : Int) * 189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 = (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441 : Int) * 189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP3 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 3 q11EdgeS000G018082F02LogP3 q11EdgeS000G018082F02LogP4 q11EdgeS000G018082F02LogP3_exact hBridge19
theorem q11EdgeS000G018082F02LogP5_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F02LogP5 := by
  have hBridge1 : q11EdgeS000G018082F02LogP5 = N3.frac (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801) (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP4 = N3.frac (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441) (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30417593548261766206070100993553621331958271427105283464169372951349686076075674469695373441 : Int) * (74264491735570821564961 : Int) * (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 : Int) = (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801 : Int) * 189743442287445804287477949677256236130349215913531408426166971835725689027509484654000542791647361 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP4 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801) (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801 : Int) * 704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 = (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801 : Int) * 704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP4 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 4 q11EdgeS000G018082F02LogP4 q11EdgeS000G018082F02LogP5 q11EdgeS000G018082F02LogP4_exact hBridge19
theorem q11EdgeS000G018082F02LogP6_exact : (q11EdgeS000G018082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F02LogP6 := by
  have hBridge1 : q11EdgeS000G018082F02LogP6 = N3.frac (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761) (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641) := rfl
  have hBridge2 : q11EdgeS000G018082F02LogP5 = N3.frac (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801) (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201) := rfl
  have hBridge3 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hInt4 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge8 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge10 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge9.trans hBridge8
  have hInt11 : (704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2258947124680838278378761720333409038353346338864524192578407214926769995529621999012344156679138116971532935600801 : Int) * (74264491735570821564961 : Int) * (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 : Int) = (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761 : Int) * 704220184907519601258918661602692960918597163698855525248873640822132994419978867192550503963821161745263408946019747863201 * 3711433588522567163857441 := rfl
  have hBridge15 : (q11EdgeS000G018082F02LogP5 * (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761) (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761 : Int) * 2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 = (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761 : Int) * 2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 := rfl
  have hBridge19 : (q11EdgeS000G018082F02LogP5 * (q11EdgeS000G018082F02LogY ^ 2)) = q11EdgeS000G018082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02LogY ^ 2) 5 q11EdgeS000G018082F02LogP5 q11EdgeS000G018082F02LogP6 q11EdgeS000G018082F02LogP5_exact hBridge19
def q11EdgeS000G018082F02LogPositive : QI := ⟨((1748726507657 : Rat) / 549755813888), ((3497453015357 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F02LogPositive_exact : logPos q11EdgeS000G018082F02LogArgument q11EdgeS000G018082F02LogK = q11EdgeS000G018082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082F02LogArgument q11EdgeS000G018082F02LogK q11EdgeS000G018082F02LogDown q11EdgeS000G018082F02LogUp q11EdgeS000G018082F02LogY q11EdgeS000G018082F02LogH0 q11EdgeS000G018082F02LogP6 q11EdgeS000G018082F02LogPositive
    q11EdgeS000G018082F02LogDown_exact q11EdgeS000G018082F02LogUp_exact q11EdgeS000G018082F02LogY_exact q11EdgeS000G018082F02LogH0_exact q11EdgeS000G018082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02LogDown = N3.frac (826996505745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082F02LogUp = N3.frac (413498252873) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G018082F02LogY = N3.frac (-272515122031) (1926508133521) := rfl
  have hBridge7 : q11EdgeS000G018082F02LogH0 = N3.frac (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828) (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465) := rfl
  have hBridge8 : q11EdgeS000G018082F02LogP6 = N3.frac (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761) (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826996505745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826996505744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926508133521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926508133520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272515122031 : Int) * 1 < (0 : Int) * 1926508133521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272515122030 rfl
  have hBridge16 : q11EdgeS000G018082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082F02LogY) = N3.frac (272515122031) (1926508133521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272515122031) (1926508133521))
  have hInt18 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272515122031 : Int) * (2456596512261896090376989708206938951338097588344363805412541840243787794799823597178569030963157632474487015231162984575726828 : Int) * (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) = (-669459698319979600900527155126445050524868835027051105683058377891929137689542314802391126770882319678873877449845336415704367292940547668 : Int) * 1926508133521 * 2440122940704555418362153162453331109582939172216534394987347165448690825665226774822187496234640325447337711997958426345991465 := rfl
  have hBridge22 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0) = N3.frac (-669459698319979600900527155126445050524868835027051105683058377891929137689542314802391126770882319678873877449845336415704367292940547668) (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-669459698319979600900527155126445050524868835027051105683058377891929137689542314802391126770882319678873877449845336415704367292940547668 : Int) * (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) = (-1338919396639959201801054310252890101049737670054102211366116755783858275379084629604782253541764639357747754899690672831408734585881095336 : Int) * 1 * 4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) = N3.frac (-1338919396639959201801054310252890101049737670054102211366116755783858275379084629604782253541764639357747754899690672831408734585881095336) (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5035249670346995601826839654808480460675955168122974916898842309605904426395461162570617199275109028148900683441731635714195229111771353251646581182118114074961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272515122031 : Int) * (167759560071951584570405646272948354708272424354161965412088558467765730311376832221187528590182397222628580326876330228066538657585133761 : Int) * (5035249670346995601826839654808480460675955168122974916898842309605904426395461162570617199275109028148900683441731635714195229111771353251646581182118114074961 : Int) = (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 1926508133521 * 2613666447981341266639003000196293434268977617064042562445012078530401477148148635911536927814878987981593291671466580179426183008120377296333928641 := rfl
  have hBridge32 : ((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) = N3.frac (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591) (5035249670346995601826839654808480460675955168122974916898842309605904426395461162570617199275109028148900683441731635714195229111771353251646581182118114074961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926508133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272515122031 : Int) * (-272515122031 : Int) * (3711433588522567163857441 : Int) = (74264491735570821564961 : Int) * 1926508133521 * 1926508133521 := rfl
  have hBridge37 : (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) = N3.frac (74264491735570821564961) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082F02LogY ^ 2) = (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogY) := pow_two q11EdgeS000G018082F02LogY
  have hBridge39 : (q11EdgeS000G018082F02LogY ^ 2) = N3.frac (74264491735570821564961) (3711433588522567163857441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3711433588522567163857441 - (74264491735570821564961 : Int) * 1) * (3711433588522567163857441 : Int) = (3637169096786996342292480 : Int) * 1 * 3711433588522567163857441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2)) = N3.frac (3637169096786996342292480) (3711433588522567163857441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5035249670346995601826839654808480460675955168122974916898842309605904426395461162570617199275109028148900683441731635714195229111771353251646581182118114074961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3711433588522567163857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4934496080497937620823605432409698875604727819924915624084228011429340177000161167225384004209441616041660174352422092717862825585537186142422991059961333678080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3637169096786996342292480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 3711433588522567163857441 * (4934496080497937620823605432409698875604727819924915624084228011429340177000161167225384004209441616041660174352422092717862825585537186142422991059961333678080 : Int) = (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 5035249670346995601826839654808480460675955168122974916898842309605904426395461162570617199275109028148900683441731635714195229111771353251646581182118114074961 * (3637169096786996342292480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))) = N3.frac (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591) (4934496080497937620823605432409698875604727819924915624084228011429340177000161167225384004209441616041660174352422092717862825585537186142422991059961333678080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4934496080497937620823605432409698875604727819924915624084228011429340177000161167225384004209441616041660174352422092717862825585537186142422991059961333678080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * (2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 : Int) = (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 1 * 4934496080497937620823605432409698875604727819924915624084228011429340177000161167225384004209441616041660174352422092717862825585537186142422991059961333678080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2)))) = N3.frac (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591) (2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G018082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G018082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413498252873 : Int) * 1099511627776 - (826996505745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826996505745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826996505745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826996505745 : Int) = (1 : Int) * 1099511627776 * (826996505745 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) / q11EdgeS000G018082F02LogDown) = N3.frac (1) (826996505745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1338919396639959201801054310252890101049737670054102211366116755783858275379084629604782253541764639357747754899690672831408734585881095336 : Int) * 2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 - (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265) * (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) = (-162329208428812314765896883354245368917196449806063971964360348196830163804794826145077465483002040300035841091930054621652436705369360670919054665435694949560297 : Int) * 4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 * 2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) = N3.frac (-162329208428812314765896883354245368917196449806063971964360348196830163804794826145077465483002040300035841091930054621652436705369360670919054665435694949560297) (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-162329208428812314765896883354245368917196449806063971964360348196830163804794826145077465483002040300035841091930054621652436705369360670919054665435694949560297 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240) * (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Int) = (34578562697450780425797198975115261176836905615111196517999106656870233709337268772887495699777680280451076452993900472565958729288271653072650045910055752207325095262116469883 : Int) * 569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogK : Rat) * L2.lo)) = N3.frac (34578562697450780425797198975115261176836905615111196517999106656870233709337268772887495699777680280451076452993900472565958729288271653072650045910055752207325095262116469883) (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1338919396639959201801054310252890101049737670054102211366116755783858275379084629604782253541764639357747754899690672831408734585881095336 : Int) * 2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 + (45717016984874761209527911405243941217485533128066664367014114713422056375724693060383132137488857367672743042366989001147006843459591650650372988591 : Int) * 4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265) * (113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648 : Int) = (-32465841681538210583776948735088694769594749792717131131838709851853928561438767219898531457821006650503197797613049467215777557367888701848144664567044525766251 : Int) * 4700916692058506815730978979824694413191632061412152457742173166119807343045312437155886990029301148842310574919741535702370369397346398265 * 2467248040248968810411802716204849437802363909962457812042114005714670088500080583612692002104720808020830087176211046358931412792768593071211495529980666839040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) = N3.frac (-32465841681538210583776948735088694769594749792717131131838709851853928561438767219898531457821006650503197797613049467215777557367888701848144664567044525766251) (113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826996505745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32465841681538210583776948735088694769594749792717131131838709851853928561438767219898531457821006650503197797613049467215777557367888701848144664567044525766251 : Int) * 826996505745 + (1 : Int) * 113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648) * (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) = (-162329208407001891243668127920617825957118137014602975059824836439797646024313295162747688074344530984746893256318671901656095331309135340665029088903051837870103 : Int) * 113986859459502359041025285488664044026469212640265550916345667064017758088703722962906370497238101330562350027540950341782631271025908999889971093485106807963648 * 826996505745 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) / q11EdgeS000G018082F02LogDown)) = N3.frac (-162329208407001891243668127920617825957118137014602975059824836439797646024313295162747688074344530984746893256318671901656095331309135340665029088903051837870103) (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-162329208407001891243668127920617825957118137014602975059824836439797646024313295162747688074344530984746893256318671901656095331309135340665029088903051837870103 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240) * (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Int) = (34578562697866781240713398219044458525166524926037206611787201026244302094526137727716334455592711377660274586425188910471468680398133963268546029764507710609719261776267617157 : Int) * 569934297297511795205126427443320220132346063201327754581728335320088790443518614814531852486190506652811750137704751708913156355129544999449855467425534039818240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) / q11EdgeS000G018082F02LogDown)) + ((q11EdgeS000G018082F02LogK : Rat) * L2.hi)) = N3.frac (34578562697866781240713398219044458525166524926037206611787201026244302094526137727716334455592711377660274586425188910471468680398133963268546029764507710609719261776267617157) (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497453015314 : Int) * 10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 ≤ (34578562697450780425797198975115261176836905615111196517999106656870233709337268772887495699777680280451076452993900472565958729288271653072650045910055752207325095262116469883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5893661561262736671059801177798217129997074407088970077480961347473880762874333424299685891656261807231831887369407190634384004765746704264504031293912215263945187956210270208 rfl
  have hInt115 : (34578562697450780425797198975115261176836905615111196517999106656870233709337268772887495699777680280451076452993900472565958729288271653072650045910055752207325095262116469883 : Int) * 1099511627776 < ((3497453015314 : Int)+1) * 10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4976972466170883690366102665954075887053593607462722018880739384186748327311187030384225479311422111774739884971457977153418812676757129495754747610535989536054812043789729791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogK : Rat) * L2.lo))) = N3.frac (3497453015314) 1099511627776 := root129_rdn_cert (3497453015314 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497453015357 : Int)-1) * 10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 < (34578562697866781240713398219044458525166524926037206611787201026244302094526137727716334455592711377660274586425188910471468680398133963268546029764507710609719261776267617157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6724765573703413214904102295244513564529837913871968109871663060280532695290790201594835571558267697692612059508616567717552162902020328923122764714538053205064866089855352831 rfl
  have hInt119 : (34578562697866781240713398219044458525166524926037206611787201026244302094526137727716334455592711377660274586425188910471468680398133963268546029764507710609719261776267617157 : Int) * 1099511627776 ≤ (3497453015357 : Int) * 10870634027433620361425903843752293017050668014551692096361700731660629090185520454683911370967683919006571772340865167787802817442503833760258778904448204800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4145868453730207146521801548507779452520830100679723986490037671380096394894730253089075799409416221313959712832248600070250654540483504837136014189910151594935133910144647168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) / q11EdgeS000G018082F02LogDown)) + ((q11EdgeS000G018082F02LogK : Rat) * L2.hi))) = N3.frac (3497453015357) 1099511627776 := root129_rup_cert (3497453015357 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082F02LogPositive.lo = N3.frac (1748726507657) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G018082F02LogPositive.hi = N3.frac (3497453015357) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497453015314 : Int) * 549755813888 = (1748726507657 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogK : Rat) * L2.lo))) = q11EdgeS000G018082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497453015357 : Int) * 1099511627776 = (3497453015357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082F02LogY * q11EdgeS000G018082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F02LogY) * q11EdgeS000G018082F02LogP6) / ((1 : Rat) - (q11EdgeS000G018082F02LogY ^ 2))))) + ((q11EdgeS000G018082F02LogUp - q11EdgeS000G018082F02LogDown) / q11EdgeS000G018082F02LogDown)) + ((q11EdgeS000G018082F02LogK : Rat) * L2.hi))) = q11EdgeS000G018082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082F02LogValue : QI := ⟨((1748726507657 : Rat) / 549755813888), ((3497453015357 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F02LogValue_exact : logI q11EdgeS000G018082F02LogArgument = q11EdgeS000G018082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082F02LogArgument q11EdgeS000G018082F02LogK q11EdgeS000G018082F02LogPositive q11EdgeS000G018082F02LogValue q11EdgeS000G018082F02LogK_exact q11EdgeS000G018082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02LogArgument = N3.frac (1541021454649401097855375290697074276041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (1541021454649401097855375290697074276041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541021454649401097855375290697074276040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F02LogPositive.lo = N3.frac (1748726507657) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G018082F02LogPositive.hi = N3.frac (3497453015357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082F02LogValue.lo = N3.frac (1748726507657) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G018082F02LogValue.hi = N3.frac (3497453015357) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748726507657 : Int) * 549755813888 = (1748726507657 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G018082F02LogPositive.lo = q11EdgeS000G018082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497453015357 : Int) * 1099511627776 = (3497453015357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082F02LogPositive.hi = q11EdgeS000G018082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082F02AtanMagnitude : Rat := ((39254985319223774429 : Rat) / 259965838000000000)
def q11EdgeS000G018082F02AtanReduced : Rat := ((259965838000000000 : Rat) / 39254985319223774429)
def q11EdgeS000G018082F02AtanRatio : Rat := ((259965838000000000 : Rat) / 39254985319223774429)
def q11EdgeS000G018082F02AtanDown : Rat := ((910188411 : Rat) / 137438953472)
def q11EdgeS000G018082F02AtanUp : Rat := ((7281507289 : Rat) / 1099511627776)
def q11EdgeS000G018082F02AtanIndex : Nat := 0
theorem q11EdgeS000G018082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082F02AtanArgument = q11EdgeS000G018082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082F02AtanArgument = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (39254985319223774429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39254985319223774429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082F02AtanMagnitude = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39254985319223774429 : Int) * 259965838000000000 = (39254985319223774429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082F02AtanArgument = q11EdgeS000G018082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082F02AtanMagnitude = q11EdgeS000G018082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G018082F02AtanMagnitude = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (39254985319223774429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38995019481223774428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (39254985319223774429 : Int) = (259965838000000000 : Int) * 1 * (39254985319223774429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082F02AtanMagnitude) = N3.frac (259965838000000000) (39254985319223774429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082F02AtanReduced = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hInt14 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 39254985319223774429 = (259965838000000000 : Int) * 39254985319223774429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082F02AtanMagnitude) = q11EdgeS000G018082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082F02AtanIndex_exact : atIdx q11EdgeS000G018082F02AtanReduced = q11EdgeS000G018082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G018082F02AtanReduced = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (39254985319223774429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39254985319223774428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 39254985319223774429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37175258615223774428 rfl
  have hBridge13 : q11EdgeS000G018082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082F02AtanIndex]
theorem q11EdgeS000G018082F02AtanRatio_exact : (q11EdgeS000G018082F02AtanReduced - (q11EdgeS000G018082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082F02AtanReduced * ((q11EdgeS000G018082F02AtanIndex : Rat) / 4)) = q11EdgeS000G018082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G018082F02AtanReduced = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 39254985319223774429) * (39254985319223774429 : Int) = (259965838000000000 : Int) * 39254985319223774429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082F02AtanReduced - ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (39254985319223774429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 39254985319223774429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082F02AtanReduced * ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082F02AtanReduced * ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (39254985319223774429 : Int) = (259965838000000000 : Int) * 39254985319223774429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F02AtanReduced - ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F02AtanReduced * ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (39254985319223774429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082F02AtanRatio = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hInt35 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39254985319223774429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 39254985319223774429 = (259965838000000000 : Int) * 39254985319223774429 := rfl
  have hBridge38 : ((q11EdgeS000G018082F02AtanReduced - ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F02AtanReduced * ((q11EdgeS000G018082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082F02AtanDown_exact : rdn q11EdgeS000G018082F02AtanRatio = q11EdgeS000G018082F02AtanDown := by
  have hBridge1 : q11EdgeS000G018082F02AtanRatio = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hInt2 : 0 < (39254985319223774429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7281507288 : Int) * 39254985319223774429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13270996280368461448 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((7281507288 : Int)+1) * 39254985319223774429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25983989038855312980 rfl
  have hBridge5 : (rdn q11EdgeS000G018082F02AtanRatio) = N3.frac (7281507288) 1099511627776 := root129_rdn_cert (7281507288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7281507288 : Int) * 137438953472 = (910188411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082F02AtanRatio) = q11EdgeS000G018082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082F02AtanUp_exact : rup q11EdgeS000G018082F02AtanRatio = q11EdgeS000G018082F02AtanUp := by
  have hBridge1 : q11EdgeS000G018082F02AtanRatio = N3.frac (259965838000000000) (39254985319223774429) := rfl
  have hInt2 : 0 < (39254985319223774429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7281507289 : Int)-1) * 39254985319223774429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13270996280368461447 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (7281507289 : Int) * 39254985319223774429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25983989038855312981 rfl
  have hBridge5 : (rup q11EdgeS000G018082F02AtanRatio) = N3.frac (7281507289) 1099511627776 := root129_rup_cert (7281507289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F02AtanUp = N3.frac (7281507289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7281507289 : Int) * 1099511627776 = (7281507289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082F02AtanRatio) = q11EdgeS000G018082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082F02AtanH0 : Rat := ((84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063 : Rat) / (35 * 2 ^ 370))
def q11EdgeS000G018082F02AtanH1 : Rat := ((4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211 : Rat) / (105 * 2 ^ 296))
def q11EdgeS000G018082F02AtanH2 : Rat := ((47178428726328452196147279677914520174572079574585657282940509287023 : Rat) / (35 * 2 ^ 222))
def q11EdgeS000G018082F02AtanH3 : Rat := ((356799752289537116227424916295516804642676901 : Rat) / (7 * 2 ^ 148))
def q11EdgeS000G018082F02AtanH4 : Rat := ((18888788114524792823485 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G018082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F02AtanP1 : Rat := ((828442943518704921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G018082F02AtanP2 : Rat := ((686317710665936111872699801069616241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G018082F02AtanP3 : Rat := ((568575064413106976261671912853603338945168270788221961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G018082F02AtanP4 : Rat := ((471031999973731595057021183071238083155008922374905262338982503010970081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G018082F02AtanP5 : Rat := ((390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G018082F02AtanP6 : Rat := ((323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G018082F02AtanH6_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 6 0 = q11EdgeS000G018082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082F02AtanH5_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 5 1 = q11EdgeS000G018082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-828442943518704921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH6)) = q11EdgeS000G018082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 5 0 q11EdgeS000G018082F02AtanH6 q11EdgeS000G018082F02AtanH5 q11EdgeS000G018082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e72990db428c52f7 : q11EdgeS000G018082F02AtanH4 = N3.frac (18888788114524792823485) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanH4_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 4 2 = q11EdgeS000G018082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH4 = N3.frac (18888788114524792823485) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e72990db428c52f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-828442943518704921 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-75312994865336811 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH5) = N3.frac (-75312994865336811) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-75312994865336811 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18888788114524792823485 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH5)) = N3.frac (18888788114524792823485) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18888788114524792823485 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18888788114524792823485 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH5)) = q11EdgeS000G018082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 4 1 q11EdgeS000G018082F02AtanH5 q11EdgeS000G018082F02AtanH4 q11EdgeS000G018082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_276e12156a20aeaf : q11EdgeS000G018082F02AtanH3 = N3.frac (356799752289537116227424916295516804642676901) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanH3_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 3 3 = q11EdgeS000G018082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH3 = N3.frac (356799752289537116227424916295516804642676901) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_276e12156a20aeaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH4 = N3.frac (18888788114524792823485) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e72990db428c52f7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-828442943518704921 : Int) * (18888788114524792823485 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-1738698136122005306653723836711350429965 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH4) = N3.frac (-1738698136122005306653723836711350429965) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-1738698136122005306653723836711350429965 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356799752289537116227424916295516804642676901 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH4)) = N3.frac (356799752289537116227424916295516804642676901) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356799752289537116227424916295516804642676901 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356799752289537116227424916295516804642676901 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH4)) = q11EdgeS000G018082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 3 2 q11EdgeS000G018082F02AtanH4 q11EdgeS000G018082F02AtanH3 q11EdgeS000G018082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_897e2cd94de416bd : q11EdgeS000G018082F02AtanH2 = N3.frac (47178428726328452196147279677914520174572079574585657282940509287023) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanH2_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 2 4 = q11EdgeS000G018082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH2 = N3.frac (47178428726328452196147279677914520174572079574585657282940509287023) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_897e2cd94de416bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH3 = N3.frac (356799752289537116227424916295516804642676901) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_276e12156a20aeaf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-828442943518704921 : Int) * (356799752289537116227424916295516804642676901 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-295588237033488903999344873966700858584632972068911798161729821 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH3) = N3.frac (-295588237033488903999344873966700858584632972068911798161729821) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-295588237033488903999344873966700858584632972068911798161729821 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47178428726328452196147279677914520174572079574585657282940509287023 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH3)) = N3.frac (47178428726328452196147279677914520174572079574585657282940509287023) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47178428726328452196147279677914520174572079574585657282940509287023 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47178428726328452196147279677914520174572079574585657282940509287023 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH3)) = q11EdgeS000G018082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 2 3 q11EdgeS000G018082F02AtanH3 q11EdgeS000G018082F02AtanH2 q11EdgeS000G018082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65b5bc3fbff785a0 : q11EdgeS000G018082F02AtanH1 = N3.frac (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanH1_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 1 5 = q11EdgeS000G018082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH1 = N3.frac (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65b5bc3fbff785a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH2 = N3.frac (47178428726328452196147279677914520174572079574585657282940509287023) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_897e2cd94de416bd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-828442943518704921 : Int) * (47178428726328452196147279677914520174572079574585657282940509287023 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-39084636364626967667405396054270448405552924000304246669609786176340897346114031540183 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH2) = N3.frac (-39084636364626967667405396054270448405552924000304246669609786176340897346114031540183) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-39084636364626967667405396054270448405552924000304246669609786176340897346114031540183 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH2)) = N3.frac (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH2)) = q11EdgeS000G018082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 1 4 q11EdgeS000G018082F02AtanH2 q11EdgeS000G018082F02AtanH1 q11EdgeS000G018082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63513ee9a0c76215 : q11EdgeS000G018082F02AtanH0 = N3.frac (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanH0_exact : hsum (-q11EdgeS000G018082F02AtanDown ^ 2) 0 6 = q11EdgeS000G018082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge8 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (-828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F02AtanH0 = N3.frac (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_63513ee9a0c76215
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F02AtanH1 = N3.frac (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65b5bc3fbff785a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-828442943518704921 : Int) * (4455898944322594432809222727207351915954870452372234635526548403604180070540260702681561211 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-1230486012485499994403574325818497491759278519643855036835040114442686942611501171758706972193109223036139777 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH1) = N3.frac (-1230486012485499994403574325818497491759278519643855036835040114442686942611501171758706972193109223036139777) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-1230486012485499994403574325818497491759278519643855036835040114442686942611501171758706972193109223036139777 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH1)) = N3.frac (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F02AtanDown ^ 2)) * q11EdgeS000G018082F02AtanH1)) = q11EdgeS000G018082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F02AtanDown ^ 2) 0 5 q11EdgeS000G018082F02AtanH1 q11EdgeS000G018082F02AtanH0 q11EdgeS000G018082F02AtanH1_exact hBridge33
theorem q11EdgeS000G018082F02AtanP0_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f7458e79560acb6b : q11EdgeS000G018082F02AtanP1 = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP1_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP1 = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f7458e79560acb6b
  have hBridge2 : q11EdgeS000G018082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP0 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828442943518704921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (828442943518704921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP0 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 0 q11EdgeS000G018082F02AtanP0 q11EdgeS000G018082F02AtanP1 q11EdgeS000G018082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb2807832b57a2e6 : q11EdgeS000G018082F02AtanP2 = N3.frac (686317710665936111872699801069616241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP2_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP2 = N3.frac (686317710665936111872699801069616241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bb2807832b57a2e6
  have hBridge2 : q11EdgeS000G018082F02AtanP1 = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f7458e79560acb6b
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828442943518704921 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (686317710665936111872699801069616241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP1 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (686317710665936111872699801069616241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686317710665936111872699801069616241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (686317710665936111872699801069616241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP1 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 1 q11EdgeS000G018082F02AtanP1 q11EdgeS000G018082F02AtanP2 q11EdgeS000G018082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f177aa1a6e594ac5 : q11EdgeS000G018082F02AtanP3 = N3.frac (568575064413106976261671912853603338945168270788221961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP3_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP3 = N3.frac (568575064413106976261671912853603338945168270788221961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f177aa1a6e594ac5
  have hBridge2 : q11EdgeS000G018082F02AtanP2 = N3.frac (686317710665936111872699801069616241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bb2807832b57a2e6
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (686317710665936111872699801069616241 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (568575064413106976261671912853603338945168270788221961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP2 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (568575064413106976261671912853603338945168270788221961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568575064413106976261671912853603338945168270788221961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (568575064413106976261671912853603338945168270788221961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP2 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 2 q11EdgeS000G018082F02AtanP2 q11EdgeS000G018082F02AtanP3 q11EdgeS000G018082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23d90f201067f557 : q11EdgeS000G018082F02AtanP4 = N3.frac (471031999973731595057021183071238083155008922374905262338982503010970081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP4_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP4 = N3.frac (471031999973731595057021183071238083155008922374905262338982503010970081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_23d90f201067f557
  have hBridge2 : q11EdgeS000G018082F02AtanP3 = N3.frac (568575064413106976261671912853603338945168270788221961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f177aa1a6e594ac5
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568575064413106976261671912853603338945168270788221961 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (471031999973731595057021183071238083155008922374905262338982503010970081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP3 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (471031999973731595057021183071238083155008922374905262338982503010970081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471031999973731595057021183071238083155008922374905262338982503010970081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (471031999973731595057021183071238083155008922374905262338982503010970081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP3 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 3 q11EdgeS000G018082F02AtanP3 q11EdgeS000G018082F02AtanP4 q11EdgeS000G018082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b007c967bab98c5 : q11EdgeS000G018082F02AtanP5 = N3.frac (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP5_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP5 = N3.frac (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b007c967bab98c5
  have hBridge2 : q11EdgeS000G018082F02AtanP4 = N3.frac (471031999973731595057021183071238083155008922374905262338982503010970081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_23d90f201067f557
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471031999973731595057021183071238083155008922374905262338982503010970081 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP4 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP4 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 4 q11EdgeS000G018082F02AtanP4 q11EdgeS000G018082F02AtanP5 q11EdgeS000G018082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bfe687e8b9bb037 : q11EdgeS000G018082F02AtanP6 = N3.frac (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanP6_exact : (q11EdgeS000G018082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G018082F02AtanP6 = N3.frac (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0bfe687e8b9bb037
  have hBridge2 : q11EdgeS000G018082F02AtanP5 = N3.frac (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8b007c967bab98c5
  have hBridge3 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910188411 : Int) * (910188411 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (828442943518704921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F02AtanDown ^ 2) = (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanDown) := pow_two q11EdgeS000G018082F02AtanDown
  have hBridge10 : (q11EdgeS000G018082F02AtanDown ^ 2) = N3.frac (828442943518704921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390223136549740741635969330806134419522907404138635398713064094903940609633275880998468601 : Int) * (828442943518704921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F02AtanP5 * (q11EdgeS000G018082F02AtanDown ^ 2)) = N3.frac (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F02AtanP5 * (q11EdgeS000G018082F02AtanDown ^ 2)) = q11EdgeS000G018082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F02AtanDown ^ 2) 5 q11EdgeS000G018082F02AtanP5 q11EdgeS000G018082F02AtanP6 q11EdgeS000G018082F02AtanP5_exact hBridge19
def q11EdgeS000G018082F02AtanSeries : QI := ⟨((18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Rat) / (455 * 2 ^ 481)), ((18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G018082F02AtanShifted : QI := ⟨((18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Rat) / (455 * 2 ^ 481)), ((18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G018082F02AtanPositive : QI := ⟨((84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Rat) / (8678436279296875 * 2 ^ 481)), ((84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS000G018082F02AtanValue : QI := ⟨((214978428167 : Rat) / 137438953472), ((859913712669 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0780016c4ccb5830 : q11EdgeS000G018082F02AtanSeries.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3808f771c57e61d3 : q11EdgeS000G018082F02AtanSeries.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanSeries_exact : atser q11EdgeS000G018082F02AtanRatio = q11EdgeS000G018082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082F02AtanRatio q11EdgeS000G018082F02AtanDown q11EdgeS000G018082F02AtanUp q11EdgeS000G018082F02AtanH0 q11EdgeS000G018082F02AtanP6 q11EdgeS000G018082F02AtanSeries
    q11EdgeS000G018082F02AtanDown_exact q11EdgeS000G018082F02AtanUp_exact q11EdgeS000G018082F02AtanH0_exact q11EdgeS000G018082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02AtanDown = N3.frac (910188411) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G018082F02AtanUp = N3.frac (7281507289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F02AtanH0 = N3.frac (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_63513ee9a0c76215
  have hBridge7 : q11EdgeS000G018082F02AtanP6 = N3.frac (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0bfe687e8b9bb037
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (910188411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910188411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (910188411 : Int) * (84170535680601697387564581014604020563652703274354540311112473379599928773164955112567213395137917207441513400063 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (76611046124145662469090257153563201271042378349139256096406907787657858985760189934793878090818495988890748457038549269893 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) = N3.frac (76611046124145662469090257153563201271042378349139256096406907787657858985760189934793878090818495988890748457038549269893) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (910188411 : Int) * (323277603872368747104310551031541443457372886195112032467875178867115273956890238093809311130048799802685521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) = N3.frac (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat)) = N3.frac (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((76611046124145662469090257153563201271042378349139256096406907787657858985760189934793878090818495988890748457038549269893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) - ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat))) = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((76611046124145662469090257153563201271042378349139256096406907787657858985760189934793878090818495988890748457038549269893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (294243528580478756732933271693933117301112573520412856798915717599400431356651608312015965834463731444863447891697131 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (18812842694580787679206845857400299256173400639538896182049821675375710211482695511527590858908912064205566283208013147780511812410920659940235041 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) + ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat))) = N3.frac (18812842694580787679206845857400299256173400639538896182049821675375710211482695511527590858908912064205566283208013147780511812410920659940235041) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7281507289 : Int) * 137438953472 - (910188411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G018082F02AtanUp - q11EdgeS000G018082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((18812842694580787679206845857400299256173400639538896182049821675375710211482695511527590858908912064205566283208013147780511812410920659940235041 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) + ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F02AtanUp - q11EdgeS000G018082F02AtanDown)) = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082F02AtanSeries.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0780016c4ccb5830
  have hBridge52 : q11EdgeS000G018082F02AtanSeries.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3808f771c57e61d3
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) - ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat))) = q11EdgeS000G018082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanH0) + ((q11EdgeS000G018082F02AtanDown * q11EdgeS000G018082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F02AtanUp - q11EdgeS000G018082F02AtanDown)) = q11EdgeS000G018082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9e8ce6f9f1a62ae : q11EdgeS000G018082F02AtanShifted.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bca746440037ce21 : q11EdgeS000G018082F02AtanShifted.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanShifted_exact : atanS q11EdgeS000G018082F02AtanReduced = q11EdgeS000G018082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082F02AtanReduced q11EdgeS000G018082F02AtanRatio q11EdgeS000G018082F02AtanIndex q11EdgeS000G018082F02AtanSeries q11EdgeS000G018082F02AtanShifted
    q11EdgeS000G018082F02AtanIndex_exact q11EdgeS000G018082F02AtanRatio_exact q11EdgeS000G018082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02AtanSeries.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0780016c4ccb5830
  have hBridge5 : q11EdgeS000G018082F02AtanSeries.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3808f771c57e61d3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082F02AtanSeries.lo) = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082F02AtanSeries.hi) = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082F02AtanShifted.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a9e8ce6f9f1a62ae
  have hBridge17 : q11EdgeS000G018082F02AtanShifted.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bca746440037ce21
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082F02AtanSeries.lo) = q11EdgeS000G018082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082F02AtanSeries.hi) = q11EdgeS000G018082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e3570e7fbcb89e6 : q11EdgeS000G018082F02AtanPositive.lo = N3.frac (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff878d47c4b59936 : q11EdgeS000G018082F02AtanPositive.hi = N3.frac (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G018082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F02AtanPositive_exact : atanP q11EdgeS000G018082F02AtanMagnitude = q11EdgeS000G018082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082F02AtanMagnitude q11EdgeS000G018082F02AtanReduced q11EdgeS000G018082F02AtanShifted q11EdgeS000G018082F02AtanPositive
    q11EdgeS000G018082F02AtanReduced_exact q11EdgeS000G018082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02AtanMagnitude = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (39254985319223774429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38995019481223774428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082F02AtanShifted.lo = N3.frac (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a9e8ce6f9f1a62ae
  have hBridge24 : q11EdgeS000G018082F02AtanShifted.hi = N3.frac (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bca746440037ce21
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (18812842697164472206976385976149848729525291757749105706368022592782569903882624230993185039482481814789647707662286173802786116784031939166951201 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F02AtanShifted.hi) = N3.frac (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (18812842694580787679206845836803252255539887668233567163474503464297830065053795535603490626950881869239953701366895539368050611270479307521435871 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F02AtanShifted.lo) = N3.frac (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082F02AtanPositive.lo = N3.frac (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e3570e7fbcb89e6
  have hBridge46 : q11EdgeS000G018082F02AtanPositive.hi = N3.frac (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff878d47c4b59936
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F02AtanShifted.hi) = q11EdgeS000G018082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F02AtanShifted.lo) = q11EdgeS000G018082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082F02AtanValue_exact : atanI q11EdgeS000G018082F02AtanArgument = q11EdgeS000G018082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082F02AtanArgument q11EdgeS000G018082F02AtanMagnitude q11EdgeS000G018082F02AtanPositive q11EdgeS000G018082F02AtanValue
    q11EdgeS000G018082F02AtanMagnitude_exact q11EdgeS000G018082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02AtanArgument = N3.frac (39254985319223774429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (39254985319223774429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39254985319223774429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F02AtanPositive.lo = N3.frac (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e3570e7fbcb89e6
  have hBridge10 : q11EdgeS000G018082F02AtanPositive.hi = N3.frac (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ff878d47c4b59936
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1719827425336 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19159286976740211310065141342219659812160223799950228635053348579513022554619454727547124403793145345639810110298609825885471883765862390688246236302705988468736 rfl
  have hInt13 : (84752874551301207793985673237380862639990913422020842188321464875554690003186981567844046672909783737012992571956317444161551114411214548408647736046189899058211 : Int) * 1099511627776 < ((1719827425336 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35024504771069254681093410429168991811207549443479408268362957596845930584227642942235105091975929928931465740388036193761318770762800093074953763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS000G018082F02AtanPositive.lo) = N3.frac (1719827425336) 1099511627776 := root129_rdn_cert (1719827425336 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1719827425338 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19159287274618757060565434628145652171460880271297312194956229470929141474459416696884978292495967319629723158203396410434226976682527906002217004155601999101951 rfl
  have hInt17 : (84752874551350487665773192616868555685164018118009963534490929762746660038267662278859464455200462400592877802502015211480504591166661035183470040187058309133277 : Int) * 1099511627776 ≤ (1719827425338 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35024504473190708930593117143242999451906892972132324708460076705429811664387680972897251203273107954941552692483249609212563677846134577760982995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS000G018082F02AtanPositive.hi) = N3.frac (1719827425338) 1099511627776 := root129_rup_cert (1719827425338 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082F02AtanValue.lo = N3.frac (214978428167) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G018082F02AtanValue.hi = N3.frac (859913712669) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719827425336 : Int) * 137438953472 = (214978428167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082F02AtanPositive.lo) = q11EdgeS000G018082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719827425338 : Int) * 549755813888 = (859913712669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082F02AtanPositive.hi) = q11EdgeS000G018082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082F02 : EV := ⟨⟨((1620424764729 : Rat) / 549755813888), ((3240849529565 : Rat) / 1099511627776)⟩, ⟨((1748726507657 : Rat) / 1099511627776), ((3497453015357 : Rat) / 2199023255552)⟩, ⟨((214978428167 : Rat) / 137438953472), ((859913712669 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G018082F02AtU_exact : edge q11EdgeS000G018082F02U q11EdgeS000G018082Y = q11EdgeS000G018082F02 := by
  refine q11Edge082_exact q11EdgeS000G018082F02U q11EdgeS000G018082Y q11EdgeS000G018082F02LogArgument q11EdgeS000G018082F02AtanArgument q11EdgeS000G018082F02LogValue q11EdgeS000G018082F02AtanValue q11EdgeS000G018082F02
    q11EdgeS000G018082F02LogArgument_exact q11EdgeS000G018082F02AtanArgument_exact q11EdgeS000G018082F02LogValue_exact q11EdgeS000G018082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F02U = N3.frac (39254985319223774429) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (39254985319223774429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39254985319223774429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082F02LogValue.lo = N3.frac (1748726507657) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G018082F02LogValue.hi = N3.frac (3497453015357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748726507657 : Int) * (1099511627776 : Int) = (1748726507657 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) = N3.frac (1748726507657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497453015357 : Int) * (2199023255552 : Int) = (3497453015357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) = N3.frac (3497453015357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082F02AtanValue.lo = N3.frac (214978428167) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G018082F02AtanValue.hi = N3.frac (859913712669) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748726507657 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649214879881 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) - (1 : Rat)) = N3.frac (649214879881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39254985319223774429 : Int) * (649214879881 : Int) * (8797864237843962212625940480000 : Int) = (25484920578750281156082674362949 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) - (1 : Rat))) = N3.frac (25484920578750281156082674362949) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (214978428167 : Int) * (1718332858953898869653504 : Int) = (87323511297432748353125 : Int) * 1600322182247321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.lo) = N3.frac (87323511297432748353125) (1718332858953898869653504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1718332858953898869653504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25484920578750281156082674362949 : Int) * 1718332858953898869653504 + (87323511297432748353125 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (25932016956593136827650674362949 : Int) * 8797864237843962212625940480000 * 1718332858953898869653504 := rfl
  have hBridge57 : ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.lo)) = N3.frac (25932016956593136827650674362949) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497453015357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298429759805 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298429759805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3519145695137584885050376192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39254985319223774429 : Int) * (1298429759805 : Int) * (3519145695137584885050376192000 : Int) = (10193968231837705336178394205269 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) - (1 : Rat))) = N3.frac (10193968231837705336178394205269) (3519145695137584885050376192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (859913712669 : Int) * (6873331435815595478614016 : Int) = (349294045190137190034375 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.hi) = N3.frac (349294045190137190034375) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3519145695137584885050376192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270703515010583452696182784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10193968231837705336178394205269 : Int) * 6873331435815595478614016 + (349294045190137190034375 : Int) * 3519145695137584885050376192000) * (270703515010583452696182784000 : Int) = (797908214075004275190461092713 : Int) * 3519145695137584885050376192000 * 6873331435815595478614016 := rfl
  have hBridge77 : ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.hi)) = N3.frac (797908214075004275190461092713) (270703515010583452696182784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3240849529458 : Int) * 8797864237843962212625940480000 ≤ (25932016956593136827650674362949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6582675504973983537452153831424 rfl
  have hInt80 : (25932016956593136827650674362949 : Int) * 1099511627776 < ((3240849529458 : Int)+1) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2215188732869978675173786648575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.lo))) = N3.frac (3240849529458) 1099511627776 := root129_rdn_cert (3240849529458 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (270703515010583452696182784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3240849529565 : Int)-1) * 270703515010583452696182784000 < (797908214075004275190461092713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78429617236105531910455820287 rfl
  have hInt84 : (797908214075004275190461092713 : Int) * 1099511627776 ≤ (3240849529565 : Int) * 270703515010583452696182784000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192273897774477920785726963712 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.hi))) = N3.frac (3240849529565) 1099511627776 := root129_rup_cert (3240849529565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082F02.g.lo = N3.frac (1620424764729) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3240849529458 : Int) * 549755813888 = (1620424764729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.lo))) = q11EdgeS000G018082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082F02.g.hi = N3.frac (3240849529565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3240849529565 : Int) * 1099511627776 = (3240849529565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F02AtanValue.hi))) = q11EdgeS000G018082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082F02.l.lo = N3.frac (1748726507657) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748726507657 : Int) * 1099511627776 = (1748726507657 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.lo) = q11EdgeS000G018082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082F02.l.hi = N3.frac (3497453015357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497453015357 : Int) * 2199023255552 = (3497453015357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F02LogValue.hi) = q11EdgeS000G018082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082F02.a.lo = N3.frac (214978428167) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214978428167 : Int) * 137438953472 = (214978428167 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G018082F02AtanValue.lo = q11EdgeS000G018082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082F02.a.hi = N3.frac (859913712669) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859913712669 : Int) * 549755813888 = (859913712669 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G018082F02AtanValue.hi = q11EdgeS000G018082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082F02_exact : edge (q11EdgeS000G018082X + frequencyEdge 2) q11EdgeS000G018082Y = q11EdgeS000G018082F02 := by
  rw [q11EdgeS000G018082F02U_exact]
  exact q11EdgeS000G018082F02AtU_exact

end Li2Lean.P0.Q11Data
end
