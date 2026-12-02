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
def q11EdgeS000G018082F04U : Rat := ((55258207141696984429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082F04LogArgument : Rat := ((3053537038751618656028953002272268456041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082F04AtanArgument : Rat := ((55258207141696984429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082F04U_exact : q11EdgeS000G018082X + frequencyEdge 4 = q11EdgeS000G018082F04U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 2 + (9 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (55258207141696984429 : Int) * 8001610911236605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G018082X + frequencyEdge 4) = N3.frac (55258207141696984429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082F04U = N3.frac (55258207141696984429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55258207141696984429 : Int) * 8001610911236605000 = (55258207141696984429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X + frequencyEdge 4) = q11EdgeS000G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082F04LogArgument_exact : q11EdgeS000G018082F04U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082F04LogArgument := by
  have hBridge1 : q11EdgeS000G018082F04U = N3.frac (55258207141696984429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55258207141696984429 : Int) * (55258207141696984429 : Int) * (64025777174820692220250291926025000000 : Int) = (3053469456514691613784953002272268456041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082F04U * q11EdgeS000G018082F04U) = N3.frac (3053469456514691613784953002272268456041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04U ^ 2) = (q11EdgeS000G018082F04U * q11EdgeS000G018082F04U) := pow_two q11EdgeS000G018082F04U
  have hBridge8 : (q11EdgeS000G018082F04U ^ 2) = N3.frac (3053469456514691613784953002272268456041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3053469456514691613784953002272268456041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082F04U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082F04LogArgument = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 = (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082F04U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082F04AtanArgument_exact : q11EdgeS000G018082F04U / q11EdgeS000G018082Y = q11EdgeS000G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G018082F04U = N3.frac (55258207141696984429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55258207141696984429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (55258207141696984429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082F04U / q11EdgeS000G018082Y) = N3.frac (55258207141696984429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082F04AtanArgument = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55258207141696984429 : Int) * 259965838000000000 = (55258207141696984429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082F04U / q11EdgeS000G018082Y) = q11EdgeS000G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082F04LogK : Int := 6
def q11EdgeS000G018082F04LogDown : Rat := ((819347600123 : Rat) / 1099511627776)
def q11EdgeS000G018082F04LogUp : Rat := ((204836900031 : Rat) / 274877906944)
def q11EdgeS000G018082F04LogY : Rat := ((-280164027653 : Rat) / 1918859227899)
theorem q11EdgeS000G018082F04LogK_exact : logRed q11EdgeS000G018082F04LogArgument = q11EdgeS000G018082F04LogK := by
  have hBridge1 : q11EdgeS000G018082F04LogArgument = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26133226021051286339892620570727321561 : Int) * 3053537038751618656028953002272268456041 + (-1246353845568469223300457305284390878272 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082F04LogArgument.num = (3053537038751618656028953002272268456041 : Int) ∧ q11EdgeS000G018082F04LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (26133226021051286339892620570727321561) (-1246353845568469223300457305284390878272) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3053537038751618656028953002272268456041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3053537038751618656028953002272268456041 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3053537038751618656028953002272268456041 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4097649739188524302096018683265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3053537038751618656028953002272268456041 : Int) * 1 * (4097649739188524302096018683265600000000 : Int) = (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082F04LogArgument / pow2z (6 : Int)) = N3.frac (3053537038751618656028953002272268456041) (4097649739188524302096018683265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4097649739188524302096018683265600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4097649739188524302096018683265599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3053537038751618656028953002272268456041 : Int) * 3 ≤ (4 : Int) * 4097649739188524302096018683265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7229987840499241240297215726245594631877 rfl
  have hBridge42 : (q11EdgeS000G018082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4097649739188524302096018683265600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4097649739188524302096018683265599999999 rfl
  have hInt45 : (2 : Int) * 4097649739188524302096018683265600000000 ≤ (3053537038751618656028953002272268456041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965311637877807363894821640285605368123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 125 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3053537038751618656028953002272268456041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G018082F04LogDown_exact : rdn (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK) = q11EdgeS000G018082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogArgument = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4097649739188524302096018683265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3053537038751618656028953002272268456041 : Int) * 1 * (4097649739188524302096018683265600000000 : Int) = (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK) = N3.frac (3053537038751618656028953002272268456041) (4097649739188524302096018683265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4097649739188524302096018683265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819347600123 : Int) * 4097649739188524302096018683265600000000 ≤ (3053537038751618656028953002272268456041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3344767060967184866744296244029410594816 rfl
  have hInt18 : (3053537038751618656028953002272268456041 : Int) * 1099511627776 < ((819347600123 : Int)+1) * 4097649739188524302096018683265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752882678221339435351722439236189405183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK)) = N3.frac (819347600123) 1099511627776 := root129_rdn_cert (819347600123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F04LogDown = N3.frac (819347600123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819347600123 : Int) * 1099511627776 = (819347600123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK)) = q11EdgeS000G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F04LogUp_exact : rup (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK) = q11EdgeS000G018082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogArgument = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4097649739188524302096018683265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3053537038751618656028953002272268456041 : Int) * 1 * (4097649739188524302096018683265600000000 : Int) = (3053537038751618656028953002272268456041 : Int) * 64025777174820692220250291926025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK) = N3.frac (3053537038751618656028953002272268456041) (4097649739188524302096018683265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4097649739188524302096018683265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819347600124 : Int)-1) * 4097649739188524302096018683265600000000 < (3053537038751618656028953002272268456041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3344767060967184866744296244029410594815 rfl
  have hInt18 : (3053537038751618656028953002272268456041 : Int) * 1099511627776 ≤ (819347600124 : Int) * 4097649739188524302096018683265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752882678221339435351722439236189405184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK)) = N3.frac (819347600124) 1099511627776 := root129_rup_cert (819347600124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082F04LogUp = N3.frac (204836900031) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819347600124 : Int) * 274877906944 = (204836900031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082F04LogArgument / pow2z q11EdgeS000G018082F04LogK)) = q11EdgeS000G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082F04LogY_exact : logCoordinate q11EdgeS000G018082F04LogDown = q11EdgeS000G018082F04LogY := by
  have hBridge1 : q11EdgeS000G018082F04LogDown = N3.frac (819347600123) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819347600123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280164027653 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082F04LogDown - (1 : Rat)) = N3.frac (-280164027653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819347600123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918859227899 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082F04LogDown + (1 : Rat)) = N3.frac (1918859227899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280164027653 : Int) * 1099511627776 * (1918859227899 : Int) = (-280164027653 : Int) * 1099511627776 * (1918859227899 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082F04LogDown - (1 : Rat)) / (q11EdgeS000G018082F04LogDown + (1 : Rat))) = N3.frac (-280164027653) (1918859227899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082F04LogDown = ((q11EdgeS000G018082F04LogDown - (1 : Rat)) / (q11EdgeS000G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082F04LogDown = N3.frac (-280164027653) (1918859227899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt23 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280164027653 : Int) * 1918859227899 = (-280164027653 : Int) * 1918859227899 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082F04LogDown = q11EdgeS000G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082F04LogH0 : Rat := ((87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284 : Rat) / 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795)
def q11EdgeS000G018082F04LogH1 : Rat := ((7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121 : Rat) / 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795)
def q11EdgeS000G018082F04LogH2 : Rat := ((1301071405443446876645970340559932312232551491165971622007869858534631607584 : Rat) / 6406165657478323421312499162796909340167221850451494649920416006563900433795)
def q11EdgeS000G018082F04LogH3 : Rat := ((50548600297346991318599947384661313381029953816685 : Rat) / 347970102068448664536892619334196274138388730408959)
def q11EdgeS000G018082F04LogH4 : Rat := ((1526246483071902561395996 : Rat) / 13500742700474870206498737)
def q11EdgeS000G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F04LogP1 : Rat := ((78491882390750948688409 : Rat) / 3682020736493146419954201)
def q11EdgeS000G018082F04LogP2 : Rat := ((6160975601243478864363611892367643197370951281 : Rat) / 13557276703965532384554257896137517174222937548401)
def q11EdgeS000G018082F04LogP3 : Rat := ((483586572305089257323153027493984555650563661287368048571503588401929 : Rat) / 49918173954376546140097396073742150702601728704816841427951293557640782601)
def q11EdgeS000G018082F04LogP4 : Rat := ((37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961 : Rat) / 183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801)
def q11EdgeS000G018082F04LogP5 : Rat := ((2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049 : Rat) / 676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001)
def q11EdgeS000G018082F04LogP6 : Rat := ((233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041 : Rat) / 2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201)
theorem q11EdgeS000G018082F04LogH6_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 6 0 = q11EdgeS000G018082F04LogH6 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082F04LogH5_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 5 1 = q11EdgeS000G018082F04LogH5 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682020736493146419954201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH6)) = q11EdgeS000G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 5 0 q11EdgeS000G018082F04LogH6 q11EdgeS000G018082F04LogH5 q11EdgeS000G018082F04LogH6_exact hBridge32
theorem q11EdgeS000G018082F04LogH4_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 4 2 = q11EdgeS000G018082F04LogH4 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH4 = N3.frac (1526246483071902561395996) (13500742700474870206498737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40502228101424610619496211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (1 : Int) * (40502228101424610619496211 : Int) = (78491882390750948688409 : Int) * 3682020736493146419954201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH5) = N3.frac (78491882390750948688409) (40502228101424610619496211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40502228101424610619496211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13500742700474870206498737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40502228101424610619496211 + (78491882390750948688409 : Int) * 9) * (13500742700474870206498737 : Int) = (1526246483071902561395996 : Int) * 9 * 40502228101424610619496211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH5)) = N3.frac (1526246483071902561395996) (13500742700474870206498737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13500742700474870206498737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13500742700474870206498737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526246483071902561395996 : Int) * 13500742700474870206498737 = (1526246483071902561395996 : Int) * 13500742700474870206498737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH5)) = q11EdgeS000G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 4 1 q11EdgeS000G018082F04LogH5 q11EdgeS000G018082F04LogH4 q11EdgeS000G018082F04LogH5_exact hBridge32
theorem q11EdgeS000G018082F04LogH3_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 3 3 = q11EdgeS000G018082F04LogH3 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH3 = N3.frac (50548600297346991318599947384661313381029953816685) (347970102068448664536892619334196274138388730408959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH4 = N3.frac (1526246483071902561395996) (13500742700474870206498737) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13500742700474870206498737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49710014581206952076698945619170896305484104344137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (1526246483071902561395996 : Int) * (49710014581206952076698945619170896305484104344137 : Int) = (119797959448577034557285966498631010792264210364 : Int) * 3682020736493146419954201 * 13500742700474870206498737 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH4) = N3.frac (119797959448577034557285966498631010792264210364) (49710014581206952076698945619170896305484104344137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49710014581206952076698945619170896305484104344137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347970102068448664536892619334196274138388730408959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49710014581206952076698945619170896305484104344137 + (119797959448577034557285966498631010792264210364 : Int) * 7) * (347970102068448664536892619334196274138388730408959 : Int) = (50548600297346991318599947384661313381029953816685 : Int) * 7 * 49710014581206952076698945619170896305484104344137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH4)) = N3.frac (50548600297346991318599947384661313381029953816685) (347970102068448664536892619334196274138388730408959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347970102068448664536892619334196274138388730408959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347970102068448664536892619334196274138388730408959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50548600297346991318599947384661313381029953816685 : Int) * 347970102068448664536892619334196274138388730408959 = (50548600297346991318599947384661313381029953816685 : Int) * 347970102068448664536892619334196274138388730408959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH4)) = q11EdgeS000G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 3 2 q11EdgeS000G018082F04LogH4 q11EdgeS000G018082F04LogH3 q11EdgeS000G018082F04LogH4_exact hBridge32
theorem q11EdgeS000G018082F04LogH2_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 2 4 = q11EdgeS000G018082F04LogH2 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH2 = N3.frac (1301071405443446876645970340559932312232551491165971622007869858534631607584) (6406165657478323421312499162796909340167221850451494649920416006563900433795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH3 = N3.frac (50548600297346991318599947384661313381029953816685) (347970102068448664536892619334196274138388730408959) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347970102068448664536892619334196274138388730408959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1281233131495664684262499832559381868033444370090298929984083201312780086759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (50548600297346991318599947384661313381029953816685 : Int) * (1281233131495664684262499832559381868033444370090298929984083201312780086759 : Int) = (3967654789556438476694101600110088839821424215134538404757331444370304165 : Int) * 3682020736493146419954201 * 347970102068448664536892619334196274138388730408959 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH3) = N3.frac (3967654789556438476694101600110088839821424215134538404757331444370304165) (1281233131495664684262499832559381868033444370090298929984083201312780086759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1281233131495664684262499832559381868033444370090298929984083201312780086759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6406165657478323421312499162796909340167221850451494649920416006563900433795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1281233131495664684262499832559381868033444370090298929984083201312780086759 + (3967654789556438476694101600110088839821424215134538404757331444370304165 : Int) * 5) * (6406165657478323421312499162796909340167221850451494649920416006563900433795 : Int) = (1301071405443446876645970340559932312232551491165971622007869858534631607584 : Int) * 5 * 1281233131495664684262499832559381868033444370090298929984083201312780086759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH3)) = N3.frac (1301071405443446876645970340559932312232551491165971622007869858534631607584) (6406165657478323421312499162796909340167221850451494649920416006563900433795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6406165657478323421312499162796909340167221850451494649920416006563900433795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6406165657478323421312499162796909340167221850451494649920416006563900433795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1301071405443446876645970340559932312232551491165971622007869858534631607584 : Int) * 6406165657478323421312499162796909340167221850451494649920416006563900433795 = (1301071405443446876645970340559932312232551491165971622007869858534631607584 : Int) * 6406165657478323421312499162796909340167221850451494649920416006563900433795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH3)) = q11EdgeS000G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 2 3 q11EdgeS000G018082F04LogH3 q11EdgeS000G018082F04LogH2 q11EdgeS000G018082F04LogH3_exact hBridge32
theorem q11EdgeS000G018082F04LogH1_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 1 5 = q11EdgeS000G018082F04LogH1 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH1 = N3.frac (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121) (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH2 = N3.frac (1301071405443446876645970340559932312232551491165971622007869858534631607584) (6406165657478323421312499162796909340167221850451494649920416006563900433795) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6406165657478323421312499162796909340167221850451494649920416006563900433795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (1301071405443446876645970340559932312232551491165971622007869858534631607584 : Int) * (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) = (102123543738036075903352552333699812838396786198747421733605900130205166073802506026179199977293856 : Int) * 3682020736493146419954201 * 6406165657478323421312499162796909340167221850451494649920416006563900433795 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH2) = N3.frac (102123543738036075903352552333699812838396786198747421733605900130205166073802506026179199977293856) (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 + (102123543738036075903352552333699812838396786198747421733605900130205166073802506026179199977293856 : Int) * 3) * (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) = (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121 : Int) * 3 * 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH2)) = N3.frac (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121) (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121 : Int) * 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 = (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121 : Int) * 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH2)) = q11EdgeS000G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 1 4 q11EdgeS000G018082F04LogH2 q11EdgeS000G018082F04LogH1 q11EdgeS000G018082F04LogH2_exact hBridge32
theorem q11EdgeS000G018082F04LogH0_exact : hsum (q11EdgeS000G018082F04LogY ^ 2) 0 6 = q11EdgeS000G018082F04LogH0 := by
  have hBridge1 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt2 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge6 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge8 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082F04LogH0 = N3.frac (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284) (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082F04LogH1 = N3.frac (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121) (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795) := rfl
  have hInt19 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78491882390750948688409 : Int) * (7964668474486515398372043117425840104912193599494009511475487187677929146523323852892122929288168121 : Int) * (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) = (625161821180717339634470565455162268974557691487503320825926406791862959705602838171989097152765662747195834092467236009489 : Int) * 3682020736493146419954201 * 23587634792245437967406071695276420876221390439885786269225643862643171941348564040597831187932622795 := rfl
  have hBridge23 : ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH1) = N3.frac (625161821180717339634470565455162268974557691487503320825926406791862959705602838171989097152765662747195834092467236009489) (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 + (625161821180717339634470565455162268974557691487503320825926406791862959705602838171989097152765662747195834092467236009489 : Int) * 1) * (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) = (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284 : Int) * 1 * 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH1)) = N3.frac (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284) (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284 : Int) * 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 = (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284 : Int) * 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082F04LogY ^ 2) * q11EdgeS000G018082F04LogH1)) = q11EdgeS000G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 0 5 q11EdgeS000G018082F04LogH1 q11EdgeS000G018082F04LogH0 q11EdgeS000G018082F04LogH1_exact hBridge32
theorem q11EdgeS000G018082F04LogP0_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F04LogP0 := by
  have hBridge1 : q11EdgeS000G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082F04LogP1_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F04LogP1 := by
  have hBridge1 : q11EdgeS000G018082F04LogP1 = N3.frac (78491882390750948688409) (3682020736493146419954201) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78491882390750948688409 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP0 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78491882390750948688409 : Int) * 3682020736493146419954201 = (78491882390750948688409 : Int) * 3682020736493146419954201 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP0 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 0 q11EdgeS000G018082F04LogP0 q11EdgeS000G018082F04LogP1 q11EdgeS000G018082F04LogP0_exact hBridge19
theorem q11EdgeS000G018082F04LogP2_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F04LogP2 := by
  have hBridge1 : q11EdgeS000G018082F04LogP2 = N3.frac (6160975601243478864363611892367643197370951281) (13557276703965532384554257896137517174222937548401) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP1 = N3.frac (78491882390750948688409) (3682020736493146419954201) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13557276703965532384554257896137517174222937548401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78491882390750948688409 : Int) * (78491882390750948688409 : Int) * (13557276703965532384554257896137517174222937548401 : Int) = (6160975601243478864363611892367643197370951281 : Int) * 3682020736493146419954201 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP1 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (6160975601243478864363611892367643197370951281) (13557276703965532384554257896137517174222937548401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13557276703965532384554257896137517174222937548401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13557276703965532384554257896137517174222937548401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6160975601243478864363611892367643197370951281 : Int) * 13557276703965532384554257896137517174222937548401 = (6160975601243478864363611892367643197370951281 : Int) * 13557276703965532384554257896137517174222937548401 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP1 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 1 q11EdgeS000G018082F04LogP1 q11EdgeS000G018082F04LogP2 q11EdgeS000G018082F04LogP1_exact hBridge19
theorem q11EdgeS000G018082F04LogP3_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F04LogP3 := by
  have hBridge1 : q11EdgeS000G018082F04LogP3 = N3.frac (483586572305089257323153027493984555650563661287368048571503588401929) (49918173954376546140097396073742150702601728704816841427951293557640782601) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP2 = N3.frac (6160975601243478864363611892367643197370951281) (13557276703965532384554257896137517174222937548401) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (13557276703965532384554257896137517174222937548401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49918173954376546140097396073742150702601728704816841427951293557640782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6160975601243478864363611892367643197370951281 : Int) * (78491882390750948688409 : Int) * (49918173954376546140097396073742150702601728704816841427951293557640782601 : Int) = (483586572305089257323153027493984555650563661287368048571503588401929 : Int) * 13557276703965532384554257896137517174222937548401 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP2 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (483586572305089257323153027493984555650563661287368048571503588401929) (49918173954376546140097396073742150702601728704816841427951293557640782601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49918173954376546140097396073742150702601728704816841427951293557640782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49918173954376546140097396073742150702601728704816841427951293557640782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483586572305089257323153027493984555650563661287368048571503588401929 : Int) * 49918173954376546140097396073742150702601728704816841427951293557640782601 = (483586572305089257323153027493984555650563661287368048571503588401929 : Int) * 49918173954376546140097396073742150702601728704816841427951293557640782601 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP2 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 2 q11EdgeS000G018082F04LogP2 q11EdgeS000G018082F04LogP3 q11EdgeS000G018082F04LogP2_exact hBridge19
theorem q11EdgeS000G018082F04LogP4_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F04LogP4 := by
  have hBridge1 : q11EdgeS000G018082F04LogP4 = N3.frac (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961) (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP3 = N3.frac (483586572305089257323153027493984555650563661287368048571503588401929) (49918173954376546140097396073742150702601728704816841427951293557640782601) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (49918173954376546140097396073742150702601728704816841427951293557640782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483586572305089257323153027493984555650563661287368048571503588401929 : Int) * (78491882390750948688409 : Int) * (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 : Int) = (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961 : Int) * 49918173954376546140097396073742150702601728704816841427951293557640782601 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP3 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961) (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961 : Int) * 183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 = (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961 : Int) * 183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP3 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 3 q11EdgeS000G018082F04LogP3 q11EdgeS000G018082F04LogP4 q11EdgeS000G018082F04LogP3_exact hBridge19
theorem q11EdgeS000G018082F04LogP5_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F04LogP5 := by
  have hBridge1 : q11EdgeS000G018082F04LogP5 = N3.frac (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049) (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP4 = N3.frac (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961) (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37957620359117445886466084479612769838865458057178982312283573130821603542893775566875540961 : Int) * (78491882390750948688409 : Int) * (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 : Int) = (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049 : Int) * 183799751627886529616151208015140941892634211219889243656303718410206534607910888628035048217656801 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP4 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049) (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049 : Int) * 676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 = (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049 : Int) * 676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP4 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 4 q11EdgeS000G018082F04LogP4 q11EdgeS000G018082F04LogP5 q11EdgeS000G018082F04LogP4_exact hBridge19
theorem q11EdgeS000G018082F04LogP6_exact : (q11EdgeS000G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F04LogP6 := by
  have hBridge1 : q11EdgeS000G018082F04LogP6 = N3.frac (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041) (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201) := rfl
  have hBridge2 : q11EdgeS000G018082F04LogP5 = N3.frac (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049) (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001) := rfl
  have hBridge3 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hInt4 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge8 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge10 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge9.trans hBridge8
  have hInt11 : (676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2979365073060620351941491197250801621398393785668274184836306032607384148652292069011348809212794774740805305421049 : Int) * (78491882390750948688409 : Int) * (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 : Int) = (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041 : Int) * 676754496856168147405510437844821717252702203488531196400738207366239596165495911571639947799598667488214991028481956171001 * 3682020736493146419954201 := rfl
  have hBridge15 : (q11EdgeS000G018082F04LogP5 * (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041) (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041 : Int) * 2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 = (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041 : Int) * 2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 := rfl
  have hBridge19 : (q11EdgeS000G018082F04LogP5 * (q11EdgeS000G018082F04LogY ^ 2)) = q11EdgeS000G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04LogY ^ 2) 5 q11EdgeS000G018082F04LogP5 q11EdgeS000G018082F04LogP6 q11EdgeS000G018082F04LogP5_exact hBridge19
def q11EdgeS000G018082F04LogPositive : QI := ⟨((4249359676681 : Rat) / 1099511627776), ((4249359676745 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F04LogPositive_exact : logPos q11EdgeS000G018082F04LogArgument q11EdgeS000G018082F04LogK = q11EdgeS000G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082F04LogArgument q11EdgeS000G018082F04LogK q11EdgeS000G018082F04LogDown q11EdgeS000G018082F04LogUp q11EdgeS000G018082F04LogY q11EdgeS000G018082F04LogH0 q11EdgeS000G018082F04LogP6 q11EdgeS000G018082F04LogPositive
    q11EdgeS000G018082F04LogDown_exact q11EdgeS000G018082F04LogUp_exact q11EdgeS000G018082F04LogY_exact q11EdgeS000G018082F04LogH0_exact q11EdgeS000G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04LogDown = N3.frac (819347600123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082F04LogUp = N3.frac (204836900031) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G018082F04LogY = N3.frac (-280164027653) (1918859227899) := rfl
  have hBridge7 : q11EdgeS000G018082F04LogH0 = N3.frac (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284) (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795) := rfl
  have hBridge8 : q11EdgeS000G018082F04LogP6 = N3.frac (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041) (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819347600123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819347600122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918859227899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918859227898 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280164027653 : Int) * 1 < (0 : Int) * 1918859227899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280164027652 rfl
  have hBridge16 : q11EdgeS000G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082F04LogY) = N3.frac (280164027653) (1918859227899) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280164027653) (1918859227899))
  have hInt18 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280164027653 : Int) * (87475322251055629590008310088873949316404673805849006858920663018792611134277578156532449064767927990401453016080984944621284 : Int) * (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) = (-24507438602099835616896413240239080023912519478680325910765235303730107564495819102824625822373455765530345401368693319712354084188366452 : Int) * 1918859227899 * 86850160429874912250373839523418787047430116114361503538094736612000748174571975318360459967615162327654257181988517708611795 := rfl
  have hBridge22 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0) = N3.frac (-24507438602099835616896413240239080023912519478680325910765235303730107564495819102824625822373455765530345401368693319712354084188366452) (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24507438602099835616896413240239080023912519478680325910765235303730107564495819102824625822373455765530345401368693319712354084188366452 : Int) * (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) = (-49014877204199671233792826480478160047825038957360651821530470607460215128991638205649251644746911531060690802737386639424708168376732904 : Int) * 1 * 166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) = N3.frac (-49014877204199671233792826480478160047825038957360651821530470607460215128991638205649251644746911531060690802737386639424708168376732904) (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4781459651200098861316761272030286492082517899093396333852550785287863822126551378404371683021602076676312051923784277381628757083469617613512026029141627982699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280164027653 : Int) * (233855972913785320298938392528468566991307140943794019272251341274131719293117035597647410122212901243776184978869903885465475404050921041 : Int) * (4781459651200098861316761272030286492082517899093396333852550785287863822126551378404371683021602076676312051923784277381628757083469617613512026029141627982699 : Int) = (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 1918859227899 * 2491824090939396985562319930418616828860359838136230740478430807575731831481543310682094266375487132701866054932234324867204080222948605855744325201 := rfl
  have hBridge32 : ((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) = N3.frac (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773) (4781459651200098861316761272030286492082517899093396333852550785287863822126551378404371683021602076676312051923784277381628757083469617613512026029141627982699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918859227899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280164027653 : Int) * (-280164027653 : Int) * (3682020736493146419954201 : Int) = (78491882390750948688409 : Int) * 1918859227899 * 1918859227899 := rfl
  have hBridge37 : (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) = N3.frac (78491882390750948688409) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082F04LogY ^ 2) = (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogY) := pow_two q11EdgeS000G018082F04LogY
  have hBridge39 : (q11EdgeS000G018082F04LogY ^ 2) = N3.frac (78491882390750948688409) (3682020736493146419954201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682020736493146419954201 - (78491882390750948688409 : Int) * 1) * (3682020736493146419954201 : Int) = (3603528854102395471265792 : Int) * 1 * 3682020736493146419954201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2)) = N3.frac (3603528854102395471265792) (3682020736493146419954201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4781459651200098861316761272030286492082517899093396333852550785287863822126551378404371683021602076676312051923784277381628757083469617613512026029141627982699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682020736493146419954201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4679530358711765317245837523760333806093336808481925812644543593248229190413518206759663673969151970210353713679835237334374884956589800168247736473123981099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603528854102395471265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 3682020736493146419954201 * (4679530358711765317245837523760333806093336808481925812644543593248229190413518206759663673969151970210353713679835237334374884956589800168247736473123981099008 : Int) = (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 4781459651200098861316761272030286492082517899093396333852550785287863822126551378404371683021602076676312051923784277381628757083469617613512026029141627982699 * (3603528854102395471265792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))) = N3.frac (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773) (4679530358711765317245837523760333806093336808481925812644543593248229190413518206759663673969151970210353713679835237334374884956589800168247736473123981099008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4679530358711765317245837523760333806093336808481925812644543593248229190413518206759663673969151970210353713679835237334374884956589800168247736473123981099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * (2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 : Int) = (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 1 * 4679530358711765317245837523760333806093336808481925812644543593248229190413518206759663673969151970210353713679835237334374884956589800168247736473123981099008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2)))) = N3.frac (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773) (2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G018082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204836900031 : Int) * 1099511627776 - (819347600123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819347600123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819347600123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819347600123 : Int) = (1 : Int) * 1099511627776 * (819347600123 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) / q11EdgeS000G018082F04LogDown) = N3.frac (1) (819347600123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49014877204199671233792826480478160047825038957360651821530470607460215128991638205649251644746911531060690802737386639424708168376732904 : Int) * 2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 - (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705) * (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) = (-264939786453653342113929004497297322716336822332632429428002260644942733872261696840744022018961372712340783300864832555861299778603780104542266113392274329537557 : Int) * 166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 * 2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) = N3.frac (-264939786453653342113929004497297322716336822332632429428002260644942733872261696840744022018961372712340783300864832555861299778603780104542266113392274329537557) (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-264939786453653342113929004497297322716336822332632429428002260644942733872261696840744022018961372712340783300864832555861299778603780104542266113392274329537557 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) * (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Int) = (332014274175392569422086877448404002599801657867427737612811254536703025293460038875863303046939980685115088926102521942477923111697431972693290374406391771659711817054611481083 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogK : Rat) * L2.lo)) = N3.frac (332014274175392569422086877448404002599801657867427737612811254536703025293460038875863303046939980685115088926102521942477923111697431972693290374406391771659711817054611481083) (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49014877204199671233792826480478160047825038957360651821530470607460215128991638205649251644746911531060690802737386639424708168376732904 : Int) * 2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 + (65518031262236969461137238030889236192293856845993476134127039712292179257601274773744674391223487373614669182562950972857001595877313590750843546773 : Int) * 166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705) * (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) = (-264939786403204458042006538012221649432552110464566159656587284021664913293796718812391040443177973431098698023181537285287827529503888875716734648514124798522347 : Int) * 166653231785374056053902722282015503842662854499363632664477223028819522779869514224192436932028528928408199592050862619830317616824468705 * 2339765179355882658622918761880166903046668404240962906322271796624114595206759103379831836984575985105176856839917618667187442478294900084123868236561990549504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) = N3.frac (-264939786403204458042006538012221649432552110464566159656587284021664913293796718812391040443177973431098698023181537285287827529503888875716734648514124798522347) (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819347600123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-264939786403204458042006538012221649432552110464566159656587284021664913293796718812391040443177973431098698023181537285287827529503888875716734648514124798522347 : Int) * 819347600123 + (1 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) * (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) = (-264939786402105035045079732105976453136308971272805469547717488301822578040529757533682509390520852158317480579311068458275579470848001369437996084734719274021867 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 * 819347600123 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) / q11EdgeS000G018082F04LogDown)) = N3.frac (-264939786402105035045079732105976453136308971272805469547717488301822578040529757533682509390520852158317480579311068458275579470848001369437996084734719274021867) (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-264939786402105035045079732105976453136308971272805469547717488301822578040529757533682509390520852158317480579311068458275579470848001369437996084734719274021867 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040) * (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Int) = (332014274180308599073180754282856913835748961009953424394343787834901418175362389030479012098393393130453406250262919912980650510289044639226328801833914075690131751863958461957 : Int) * 900809594052014823569823723323864257672967335632770718934074641700284119154602254801235257239061754265493089883368283186867165354143536532387689271076366361559040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) / q11EdgeS000G018082F04LogDown)) + ((q11EdgeS000G018082F04LogK : Rat) * L2.hi)) = N3.frac (332014274180308599073180754282856913835748961009953424394343787834901418175362389030479012098393393130453406250262919912980650510289044639226328801833914075690131751863958461957) (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249359676681 : Int) * 85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 ≤ (332014274175392569422086877448404002599801657867427737612811254536703025293460038875863303046939980685115088926102521942477923111697431972693290374406391771659711817054611481083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40590345935963073706791116863772789344344006275671268934649781595754282487356714121034516983140148023044966384373569529631160446210643935587000934680471304778587452827561361408 rfl
  have hInt115 : (332014274175392569422086877448404002599801657867427737612811254536703025293460038875863303046939980685115088926102521942477923111697431972693290374406391771659711817054611481083 : Int) * 1099511627776 < ((4249359676681 : Int)+1) * 85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45317551446011606580553217101897248656999466742285533331859717162588853265760108579583774608414661000382337872386863971313660468453008153759664378189207799221412547172438638591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogK : Rat) * L2.lo))) = N3.frac (4249359676681) 1099511627776 := root129_rdn_cert (4249359676681 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249359676745 : Int)-1) * 85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 < (332014274180308599073180754282856913835748961009953424394343787834901418175362389030479012098393393130453406250262919912980650510289044639226328801833914075690131751863958461957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33624574740868072839876588485019678855443207199554908747588325587761480022440422886040603119017083659544623271886894043165455663041522130741378990923675695843490613190440517631 rfl
  have hInt119 : (332014274180308599073180754282856913835748961009953424394343787834901418175362389030479012098393393130453406250262919912980650510289044639226328801833914075690131751863958461957 : Int) * 1099511627776 ≤ (4249359676745 : Int) * 85907897381974680287344333965670038001343473017956802266509498758343135753116822700618291591554809023427304256760433500944820914663652089346665312869679104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52283322641106607447467745480650359145900265818401893518921173170581655730676399814577688472537725363882680984873539457779365251622129958605286321946003408156509386809559482368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) / q11EdgeS000G018082F04LogDown)) + ((q11EdgeS000G018082F04LogK : Rat) * L2.hi))) = N3.frac (4249359676745) 1099511627776 := root129_rup_cert (4249359676745 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082F04LogPositive.lo = N3.frac (4249359676681) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G018082F04LogPositive.hi = N3.frac (4249359676745) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249359676681 : Int) * 1099511627776 = (4249359676681 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogK : Rat) * L2.lo))) = q11EdgeS000G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249359676745 : Int) * 1099511627776 = (4249359676745 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082F04LogY * q11EdgeS000G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082F04LogY) * q11EdgeS000G018082F04LogP6) / ((1 : Rat) - (q11EdgeS000G018082F04LogY ^ 2))))) + ((q11EdgeS000G018082F04LogUp - q11EdgeS000G018082F04LogDown) / q11EdgeS000G018082F04LogDown)) + ((q11EdgeS000G018082F04LogK : Rat) * L2.hi))) = q11EdgeS000G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082F04LogValue : QI := ⟨((4249359676681 : Rat) / 1099511627776), ((4249359676745 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082F04LogValue_exact : logI q11EdgeS000G018082F04LogArgument = q11EdgeS000G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082F04LogArgument q11EdgeS000G018082F04LogK q11EdgeS000G018082F04LogPositive q11EdgeS000G018082F04LogValue q11EdgeS000G018082F04LogK_exact q11EdgeS000G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04LogArgument = N3.frac (3053537038751618656028953002272268456041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (3053537038751618656028953002272268456041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3053537038751618656028953002272268456040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F04LogPositive.lo = N3.frac (4249359676681) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082F04LogPositive.hi = N3.frac (4249359676745) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082F04LogValue.lo = N3.frac (4249359676681) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082F04LogValue.hi = N3.frac (4249359676745) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249359676681 : Int) * 1099511627776 = (4249359676681 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082F04LogPositive.lo = q11EdgeS000G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249359676745 : Int) * 1099511627776 = (4249359676745 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082F04LogPositive.hi = q11EdgeS000G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082F04AtanMagnitude : Rat := ((55258207141696984429 : Rat) / 259965838000000000)
def q11EdgeS000G018082F04AtanReduced : Rat := ((259965838000000000 : Rat) / 55258207141696984429)
def q11EdgeS000G018082F04AtanRatio : Rat := ((259965838000000000 : Rat) / 55258207141696984429)
def q11EdgeS000G018082F04AtanDown : Rat := ((2586362067 : Rat) / 549755813888)
def q11EdgeS000G018082F04AtanUp : Rat := ((5172724135 : Rat) / 1099511627776)
def q11EdgeS000G018082F04AtanIndex : Nat := 0
theorem q11EdgeS000G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082F04AtanArgument = q11EdgeS000G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082F04AtanArgument = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (55258207141696984429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55258207141696984429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082F04AtanMagnitude = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55258207141696984429 : Int) * 259965838000000000 = (55258207141696984429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082F04AtanArgument = q11EdgeS000G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082F04AtanMagnitude = q11EdgeS000G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G018082F04AtanMagnitude = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (55258207141696984429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54998241303696984428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (55258207141696984429 : Int) = (259965838000000000 : Int) * 1 * (55258207141696984429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082F04AtanMagnitude) = N3.frac (259965838000000000) (55258207141696984429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082F04AtanReduced = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hInt14 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 55258207141696984429 = (259965838000000000 : Int) * 55258207141696984429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082F04AtanMagnitude) = q11EdgeS000G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082F04AtanIndex_exact : atIdx q11EdgeS000G018082F04AtanReduced = q11EdgeS000G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G018082F04AtanReduced = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (55258207141696984429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55258207141696984428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 55258207141696984429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53178480437696984428 rfl
  have hBridge13 : q11EdgeS000G018082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082F04AtanIndex]
theorem q11EdgeS000G018082F04AtanRatio_exact : (q11EdgeS000G018082F04AtanReduced - (q11EdgeS000G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082F04AtanReduced * ((q11EdgeS000G018082F04AtanIndex : Rat) / 4)) = q11EdgeS000G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G018082F04AtanReduced = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 55258207141696984429) * (55258207141696984429 : Int) = (259965838000000000 : Int) * 55258207141696984429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082F04AtanReduced - ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (55258207141696984429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55258207141696984429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082F04AtanReduced * ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082F04AtanReduced * ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (55258207141696984429 : Int) = (259965838000000000 : Int) * 55258207141696984429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F04AtanReduced - ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F04AtanReduced * ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (55258207141696984429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082F04AtanRatio = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hInt35 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55258207141696984429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 55258207141696984429 = (259965838000000000 : Int) * 55258207141696984429 := rfl
  have hBridge38 : ((q11EdgeS000G018082F04AtanReduced - ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082F04AtanReduced * ((q11EdgeS000G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082F04AtanDown_exact : rdn q11EdgeS000G018082F04AtanRatio = q11EdgeS000G018082F04AtanDown := by
  have hBridge1 : q11EdgeS000G018082F04AtanRatio = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hInt2 : 0 < (55258207141696984429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5172724134 : Int) * 55258207141696984429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22104767217089490514 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((5172724134 : Int)+1) * 55258207141696984429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33153439924607493914 rfl
  have hBridge5 : (rdn q11EdgeS000G018082F04AtanRatio) = N3.frac (5172724134) 1099511627776 := root129_rdn_cert (5172724134 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5172724134 : Int) * 549755813888 = (2586362067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082F04AtanRatio) = q11EdgeS000G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082F04AtanUp_exact : rup q11EdgeS000G018082F04AtanRatio = q11EdgeS000G018082F04AtanUp := by
  have hBridge1 : q11EdgeS000G018082F04AtanRatio = N3.frac (259965838000000000) (55258207141696984429) := rfl
  have hInt2 : 0 < (55258207141696984429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5172724135 : Int)-1) * 55258207141696984429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22104767217089490513 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (5172724135 : Int) * 55258207141696984429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33153439924607493915 rfl
  have hBridge5 : (rup q11EdgeS000G018082F04AtanRatio) = N3.frac (5172724135) 1099511627776 := root129_rup_cert (5172724135 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082F04AtanUp = N3.frac (5172724135) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5172724135 : Int) * 1099511627776 = (5172724135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082F04AtanRatio) = q11EdgeS000G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082F04AtanH0 : Rat := ((970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G018082F04AtanH1 : Rat := ((3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G018082F04AtanH2 : Rat := ((2125704269093310582515249014589069393695771440765313266018119363873259893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G018082F04AtanH3 : Rat := ((1004765079148036685427639683835633725684673163895 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G018082F04AtanH4 : Rat := ((3324485800521555681829583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082F04AtanP1 : Rat := ((6689268741616512489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082F04AtanP2 : Rat := ((44746316297567760523587700347092975121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082F04AtanP3 : Rat := ((299320134911805537634003761790436885048368446667262786169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082F04AtanP4 : Rat := ((2002232822201978176148133489911902478104246663740623099996756778347124964641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082F04AtanP5 : Rat := ((13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082F04AtanP6 : Rat := ((89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082F04AtanH6_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 6 0 = q11EdgeS000G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082F04AtanH5_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 5 1 = q11EdgeS000G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6689268741616512489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH6)) = q11EdgeS000G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 5 0 q11EdgeS000G018082F04AtanH6 q11EdgeS000G018082F04AtanH5 q11EdgeS000G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b3dff30b7706050 : q11EdgeS000G018082F04AtanH4 = N3.frac (3324485800521555681829583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanH4_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 4 2 = q11EdgeS000G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH4 = N3.frac (3324485800521555681829583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b3dff30b7706050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6689268741616512489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-6689268741616512489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH5) = N3.frac (-6689268741616512489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-6689268741616512489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324485800521555681829583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH5)) = N3.frac (3324485800521555681829583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324485800521555681829583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324485800521555681829583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH5)) = q11EdgeS000G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 4 1 q11EdgeS000G018082F04AtanH5 q11EdgeS000G018082F04AtanH4 q11EdgeS000G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_920bda6166cdf89a : q11EdgeS000G018082F04AtanH3 = N3.frac (1004765079148036685427639683835633725684673163895) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanH3_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 3 3 = q11EdgeS000G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH3 = N3.frac (1004765079148036685427639683835633725684673163895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_920bda6166cdf89a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH4 = N3.frac (3324485800521555681829583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b3dff30b7706050
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6689268741616512489 : Int) * (3324485800521555681829583 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2470930994152976770519808115835761254351343 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH4) = N3.frac (-2470930994152976770519808115835761254351343) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2470930994152976770519808115835761254351343 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004765079148036685427639683835633725684673163895 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH4)) = N3.frac (1004765079148036685427639683835633725684673163895) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004765079148036685427639683835633725684673163895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004765079148036685427639683835633725684673163895 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH4)) = q11EdgeS000G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 3 2 q11EdgeS000G018082F04AtanH4 q11EdgeS000G018082F04AtanH3 q11EdgeS000G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64cb8a6622452f15 : q11EdgeS000G018082F04AtanH2 = N3.frac (2125704269093310582515249014589069393695771440765313266018119363873259893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanH2_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 2 4 = q11EdgeS000G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH2 = N3.frac (2125704269093310582515249014589069393695771440765313266018119363873259893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64cb8a6622452f15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH3 = N3.frac (1004765079148036685427639683835633725684673163895) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_920bda6166cdf89a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6689268741616512489 : Int) * (1004765079148036685427639683835633725684673163895 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-6721143636612802931158198450889131834024532633158594387619411384655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH3) = N3.frac (-6721143636612802931158198450889131834024532633158594387619411384655) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-6721143636612802931158198450889131834024532633158594387619411384655 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125704269093310582515249014589069393695771440765313266018119363873259893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH3)) = N3.frac (2125704269093310582515249014589069393695771440765313266018119363873259893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125704269093310582515249014589069393695771440765313266018119363873259893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125704269093310582515249014589069393695771440765313266018119363873259893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH3)) = q11EdgeS000G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 2 3 q11EdgeS000G018082F04AtanH3 q11EdgeS000G018082F04AtanH2 q11EdgeS000G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_377241de7dd20419 : q11EdgeS000G018082F04AtanH1 = N3.frac (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanH1_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 1 5 = q11EdgeS000G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH1 = N3.frac (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_377241de7dd20419
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH2 = N3.frac (2125704269093310582515249014589069393695771440765313266018119363873259893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64cb8a6622452f15
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6689268741616512489 : Int) * (2125704269093310582515249014589069393695771440765313266018119363873259893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-14219407121166658121640399069598230905968050846693044107168962746861751976134504850177303677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH2) = N3.frac (-14219407121166658121640399069598230905968050846693044107168962746861751976134504850177303677) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-14219407121166658121640399069598230905968050846693044107168962746861751976134504850177303677 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH2)) = N3.frac (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH2)) = q11EdgeS000G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 1 4 q11EdgeS000G018082F04AtanH2 q11EdgeS000G018082F04AtanH1 q11EdgeS000G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c16ec1071364d5f9 : q11EdgeS000G018082F04AtanH0 = N3.frac (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanH0_exact : hsum (-q11EdgeS000G018082F04AtanDown ^ 2) 0 6 = q11EdgeS000G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge8 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (-6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082F04AtanH0 = N3.frac (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c16ec1071364d5f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082F04AtanH1 = N3.frac (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_377241de7dd20419
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6689268741616512489 : Int) * (3212281595019067678627523191596844190159005693922894750670846536125644549218863048668419794145929 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-7162604954277027481040206694937143380744896968073183808673686176978173116430208698928608822243571091697054439002427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH1) = N3.frac (-7162604954277027481040206694937143380744896968073183808673686176978173116430208698928608822243571091697054439002427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-7162604954277027481040206694937143380744896968073183808673686176978173116430208698928608822243571091697054439002427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH1)) = N3.frac (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082F04AtanDown ^ 2)) * q11EdgeS000G018082F04AtanH1)) = q11EdgeS000G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082F04AtanDown ^ 2) 0 5 q11EdgeS000G018082F04AtanH1 q11EdgeS000G018082F04AtanH0 q11EdgeS000G018082F04AtanH1_exact hBridge33
theorem q11EdgeS000G018082F04AtanP0_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_75c804844e2b3e15 : q11EdgeS000G018082F04AtanP1 = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP1_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP1 = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75c804844e2b3e15
  have hBridge2 : q11EdgeS000G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP0 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6689268741616512489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6689268741616512489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP0 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 0 q11EdgeS000G018082F04AtanP0 q11EdgeS000G018082F04AtanP1 q11EdgeS000G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f5ad35609c57e6e : q11EdgeS000G018082F04AtanP2 = N3.frac (44746316297567760523587700347092975121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP2_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP2 = N3.frac (44746316297567760523587700347092975121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f5ad35609c57e6e
  have hBridge2 : q11EdgeS000G018082F04AtanP1 = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75c804844e2b3e15
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6689268741616512489 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (44746316297567760523587700347092975121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP1 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (44746316297567760523587700347092975121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44746316297567760523587700347092975121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (44746316297567760523587700347092975121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP1 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 1 q11EdgeS000G018082F04AtanP1 q11EdgeS000G018082F04AtanP2 q11EdgeS000G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1fd96deb661442fc : q11EdgeS000G018082F04AtanP3 = N3.frac (299320134911805537634003761790436885048368446667262786169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP3_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP3 = N3.frac (299320134911805537634003761790436885048368446667262786169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1fd96deb661442fc
  have hBridge2 : q11EdgeS000G018082F04AtanP2 = N3.frac (44746316297567760523587700347092975121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0f5ad35609c57e6e
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44746316297567760523587700347092975121 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (299320134911805537634003761790436885048368446667262786169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP2 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (299320134911805537634003761790436885048368446667262786169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (299320134911805537634003761790436885048368446667262786169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (299320134911805537634003761790436885048368446667262786169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP2 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 2 q11EdgeS000G018082F04AtanP2 q11EdgeS000G018082F04AtanP3 q11EdgeS000G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c19ff4e5ef4577f : q11EdgeS000G018082F04AtanP4 = N3.frac (2002232822201978176148133489911902478104246663740623099996756778347124964641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP4_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP4 = N3.frac (2002232822201978176148133489911902478104246663740623099996756778347124964641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c19ff4e5ef4577f
  have hBridge2 : q11EdgeS000G018082F04AtanP3 = N3.frac (299320134911805537634003761790436885048368446667262786169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1fd96deb661442fc
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (299320134911805537634003761790436885048368446667262786169 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2002232822201978176148133489911902478104246663740623099996756778347124964641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP3 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (2002232822201978176148133489911902478104246663740623099996756778347124964641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2002232822201978176148133489911902478104246663740623099996756778347124964641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2002232822201978176148133489911902478104246663740623099996756778347124964641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP3 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 3 q11EdgeS000G018082F04AtanP3 q11EdgeS000G018082F04AtanP4 q11EdgeS000G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0816c2a9d05a3cfc : q11EdgeS000G018082F04AtanP5 = N3.frac (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP5_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP5 = N3.frac (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0816c2a9d05a3cfc
  have hBridge2 : q11EdgeS000G018082F04AtanP4 = N3.frac (2002232822201978176148133489911902478104246663740623099996756778347124964641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c19ff4e5ef4577f
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2002232822201978176148133489911902478104246663740623099996756778347124964641 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP4 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP4 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 4 q11EdgeS000G018082F04AtanP4 q11EdgeS000G018082F04AtanP5 q11EdgeS000G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_365843608ade90ad : q11EdgeS000G018082F04AtanP6 = N3.frac (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanP6_exact : (q11EdgeS000G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G018082F04AtanP6 = N3.frac (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_365843608ade90ad
  have hBridge2 : q11EdgeS000G018082F04AtanP5 = N3.frac (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0816c2a9d05a3cfc
  have hBridge3 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2586362067 : Int) * (2586362067 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6689268741616512489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082F04AtanDown ^ 2) = (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanDown) := pow_two q11EdgeS000G018082F04AtanDown
  have hBridge10 : (q11EdgeS000G018082F04AtanDown ^ 2) = N3.frac (6689268741616512489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13393473430994304942845137165663694301193017534615005346803499916567185086540178904925859901449 : Int) * (6689268741616512489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082F04AtanP5 * (q11EdgeS000G018082F04AtanDown ^ 2)) = N3.frac (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082F04AtanP5 * (q11EdgeS000G018082F04AtanDown ^ 2)) = q11EdgeS000G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082F04AtanDown ^ 2) 5 q11EdgeS000G018082F04AtanP5 q11EdgeS000G018082F04AtanP6 q11EdgeS000G018082F04AtanP5_exact hBridge19
def q11EdgeS000G018082F04AtanSeries : QI := ⟨((9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Rat) / (5005 * 2 ^ 507)), ((9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082F04AtanShifted : QI := ⟨((9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Rat) / (5005 * 2 ^ 507)), ((9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082F04AtanPositive : QI := ⟨((62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G018082F04AtanValue : QI := ⟨((1721936140205 : Rat) / 1099511627776), ((1721936140207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b63c6ca879f2e90f : q11EdgeS000G018082F04AtanSeries.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e26292d663203478 : q11EdgeS000G018082F04AtanSeries.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanSeries_exact : atser q11EdgeS000G018082F04AtanRatio = q11EdgeS000G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082F04AtanRatio q11EdgeS000G018082F04AtanDown q11EdgeS000G018082F04AtanUp q11EdgeS000G018082F04AtanH0 q11EdgeS000G018082F04AtanP6 q11EdgeS000G018082F04AtanSeries
    q11EdgeS000G018082F04AtanDown_exact q11EdgeS000G018082F04AtanUp_exact q11EdgeS000G018082F04AtanH0_exact q11EdgeS000G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04AtanDown = N3.frac (2586362067) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082F04AtanUp = N3.frac (5172724135) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082F04AtanH0 = N3.frac (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c16ec1071364d5f9
  have hBridge7 : q11EdgeS000G018082F04AtanP6 = N3.frac (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_365843608ade90ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2586362067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2586362067 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2586362067 : Int) * (970858270074205690763074507860843707013784030727300532714437275794437606276574839256548591911542077818383616626720943813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (2510991002153166873745148191425979478436112863203452519121513113365550714472014274939759759462275449543829501297621547672381541471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) = N3.frac (2510991002153166873745148191425979478436112863203452519121513113365550714472014274939759759462275449543829501297621547672381541471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2586362067 : Int) * (89592543163621468244493436331269947063100020712328663645606656864395113153228726202694731656489272554016617696561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) = N3.frac (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat)) = N3.frac (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2510991002153166873745148191425979478436112863203452519121513113365550714472014274939759759462275449543829501297621547672381541471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) - ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat))) = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2510991002153166873745148191425979478436112863203452519121513113365550714472014274939759759462275449543829501297621547672381541471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (231718755124450739814402905357676237021099948997281174889798988516756683559683536025378607137087928926132788498026286751587 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (9865706029799673149310687309375916873293209536535575590957361377260527587054945964658097544022891380705361446928495914499863704658509049118832463146791907 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) + ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat))) = N3.frac (9865706029799673149310687309375916873293209536535575590957361377260527587054945964658097544022891380705361446928495914499863704658509049118832463146791907) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5172724135 : Int) * 549755813888 - (2586362067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082F04AtanUp - q11EdgeS000G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((9865706029799673149310687309375916873293209536535575590957361377260527587054945964658097544022891380705361446928495914499863704658509049118832463146791907 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) + ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F04AtanUp - q11EdgeS000G018082F04AtanDown)) = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082F04AtanSeries.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b63c6ca879f2e90f
  have hBridge52 : q11EdgeS000G018082F04AtanSeries.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e26292d663203478
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) - ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat))) = q11EdgeS000G018082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanH0) + ((q11EdgeS000G018082F04AtanDown * q11EdgeS000G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G018082F04AtanUp - q11EdgeS000G018082F04AtanDown)) = q11EdgeS000G018082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e231f981ff673f0 : q11EdgeS000G018082F04AtanShifted.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1de1f1a64fc4d2bc : q11EdgeS000G018082F04AtanShifted.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanShifted_exact : atanS q11EdgeS000G018082F04AtanReduced = q11EdgeS000G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082F04AtanReduced q11EdgeS000G018082F04AtanRatio q11EdgeS000G018082F04AtanIndex q11EdgeS000G018082F04AtanSeries q11EdgeS000G018082F04AtanShifted
    q11EdgeS000G018082F04AtanIndex_exact q11EdgeS000G018082F04AtanRatio_exact q11EdgeS000G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04AtanSeries.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b63c6ca879f2e90f
  have hBridge5 : q11EdgeS000G018082F04AtanSeries.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e26292d663203478
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082F04AtanSeries.lo) = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082F04AtanSeries.hi) = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082F04AtanShifted.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e231f981ff673f0
  have hBridge17 : q11EdgeS000G018082F04AtanShifted.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1de1f1a64fc4d2bc
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082F04AtanSeries.lo) = q11EdgeS000G018082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082F04AtanSeries.hi) = q11EdgeS000G018082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d62b72a0e608e60 : q11EdgeS000G018082F04AtanPositive.lo = N3.frac (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bec6cbb7377d58d6 : q11EdgeS000G018082F04AtanPositive.hi = N3.frac (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082F04AtanPositive_exact : atanP q11EdgeS000G018082F04AtanMagnitude = q11EdgeS000G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082F04AtanMagnitude q11EdgeS000G018082F04AtanReduced q11EdgeS000G018082F04AtanShifted q11EdgeS000G018082F04AtanPositive
    q11EdgeS000G018082F04AtanReduced_exact q11EdgeS000G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04AtanMagnitude = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (55258207141696984429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54998241303696984428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082F04AtanShifted.lo = N3.frac (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e231f981ff673f0
  have hBridge24 : q11EdgeS000G018082F04AtanShifted.hi = N3.frac (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1de1f1a64fc4d2bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (9865706031706942618833580512264697895646090073678121209126084596260781564462781115145515381999225858956432896593404824444033644550076080158241382575256547 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F04AtanShifted.hi) = N3.frac (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (9865706029799673149310687309197493431847382466878485353831950674754280626327039459992952322864988734364405124188954387004305999385386801975352222348069917 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F04AtanShifted.lo) = N3.frac (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082F04AtanPositive.lo = N3.frac (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d62b72a0e608e60
  have hBridge46 : q11EdgeS000G018082F04AtanPositive.hi = N3.frac (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bec6cbb7377d58d6
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082F04AtanShifted.hi) = q11EdgeS000G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082F04AtanShifted.lo) = q11EdgeS000G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082F04AtanValue_exact : atanI q11EdgeS000G018082F04AtanArgument = q11EdgeS000G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082F04AtanArgument q11EdgeS000G018082F04AtanMagnitude q11EdgeS000G018082F04AtanPositive q11EdgeS000G018082F04AtanValue
    q11EdgeS000G018082F04AtanMagnitude_exact q11EdgeS000G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04AtanArgument = N3.frac (55258207141696984429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (55258207141696984429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55258207141696984429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082F04AtanPositive.lo = N3.frac (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d62b72a0e608e60
  have hBridge10 : q11EdgeS000G018082F04AtanPositive.hi = N3.frac (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bec6cbb7377d58d6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721936140205 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33265828455187127106555900341727856471234795675924630248662095927266871664121451426058620714256497251008060226508594608371008564460022844332229043533491749133473697234944 rfl
  have hInt13 : (62641071866658684596582831529103020019126169821781079828928262110338429182426141283888723531548950994644882289479385624832782942427542786915394795077535458841664414420969 : Int) * 1099511627776 < ((1721936140205 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6732511370301618155690228644166024771060842606413112113066110365021091351028441511418837323075412677068570276563764169463787258323562097640205723519308250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G018082F04AtanPositive.lo) = N3.frac (1721936140205) 1099511627776 := root129_rdn_cert (1721936140205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721936140207 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33265828675080325759601401502778094175265044261179474838676263062834831009467956985069717881638620002134522466244988382152312077519553103454366765862663023354471207927807 rfl
  have hInt17 : (62641071866695062874933818353105860559093229087750886527911921506002484931781621870235122816594149257027277433601371759049576915811676883016003885432358890257764381224983 : Int) * 1099511627776 ≤ (1721936140207 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6732511150408419502644727483115787067030594021158267523051943229453132005681935952407740155693289925942108036827370395682483745264031838518068001190136976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G018082F04AtanPositive.hi) = N3.frac (1721936140207) 1099511627776 := root129_rup_cert (1721936140207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082F04AtanValue.lo = N3.frac (1721936140205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082F04AtanValue.hi = N3.frac (1721936140207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721936140205 : Int) * 1099511627776 = (1721936140205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082F04AtanPositive.lo) = q11EdgeS000G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721936140207 : Int) * 1099511627776 = (1721936140207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082F04AtanPositive.hi) = q11EdgeS000G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082F04 : EV := ⟨⟨((1783909594565 : Rat) / 274877906944), ((3567819189241 : Rat) / 549755813888)⟩, ⟨((4249359676681 : Rat) / 2199023255552), ((4249359676745 : Rat) / 2199023255552)⟩, ⟨((1721936140205 : Rat) / 1099511627776), ((1721936140207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082F04AtU_exact : edge q11EdgeS000G018082F04U q11EdgeS000G018082Y = q11EdgeS000G018082F04 := by
  refine q11Edge082_exact q11EdgeS000G018082F04U q11EdgeS000G018082Y q11EdgeS000G018082F04LogArgument q11EdgeS000G018082F04AtanArgument q11EdgeS000G018082F04LogValue q11EdgeS000G018082F04AtanValue q11EdgeS000G018082F04
    q11EdgeS000G018082F04LogArgument_exact q11EdgeS000G018082F04AtanArgument_exact q11EdgeS000G018082F04LogValue_exact q11EdgeS000G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082F04U = N3.frac (55258207141696984429) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (55258207141696984429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55258207141696984429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082F04LogValue.lo = N3.frac (4249359676681) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082F04LogValue.hi = N3.frac (4249359676745) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249359676681 : Int) * (2199023255552 : Int) = (4249359676681 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) = N3.frac (4249359676681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249359676745 : Int) * (2199023255552 : Int) = (4249359676745 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) = N3.frac (4249359676745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082F04AtanValue.lo = N3.frac (1721936140205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082F04AtanValue.hi = N3.frac (1721936140207) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249359676681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050336421129 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050336421129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55258207141696984429 : Int) * (2050336421129 : Int) * (17595728475687924425251880960000 : Int) = (113297914668911943641927499600341 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (113297914668911943641927499600341) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1721936140205 : Int) * (13746662871631190957228032 : Int) = (699444643235747369984375 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.lo) = N3.frac (699444643235747369984375) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((113297914668911943641927499600341 : Int) * 13746662871631190957228032 + (699444643235747369984375 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (114193203812253700275507499600341 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.lo)) = N3.frac (114193203812253700275507499600341) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249359676745 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050336421193 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050336421193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55258207141696984429 : Int) * (2050336421193 : Int) * (17595728475687924425251880960000 : Int) = (113297914672448468898996106603797 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (113297914672448468898996106603797) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1721936140207 : Int) * (13746662871631190957228032 : Int) = (699444643236559763228125 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.hi) = N3.frac (699444643236559763228125) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((113297914672448468898996106603797 : Int) * 13746662871631190957228032 + (699444643236559763228125 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (114193203815791265395928106603797 : Int) * 17595728475687924425251880960000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.hi)) = N3.frac (114193203815791265395928106603797) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7135638378260 : Int) * 17595728475687924425251880960000 ≤ (114193203812253700275507499600341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6511801332696104637630425071616 rfl
  have hInt80 : (114193203812253700275507499600341 : Int) * 1099511627776 < ((7135638378260 : Int)+1) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11083927142991819787621455888383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.lo))) = N3.frac (7135638378260) 1099511627776 := root129_rdn_cert (7135638378260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7135638378482 : Int)-1) * 17595728475687924425251880960000 < (114193203815791265395928106603797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7449792122927870800856950505471 rfl
  have hInt84 : (114193203815791265395928106603797 : Int) * 1099511627776 ≤ (7135638378482 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10145936352760053624394930454528 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.hi))) = N3.frac (7135638378482) 1099511627776 := root129_rup_cert (7135638378482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082F04.g.lo = N3.frac (1783909594565) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7135638378260 : Int) * 274877906944 = (1783909594565 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.lo))) = q11EdgeS000G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082F04.g.hi = N3.frac (3567819189241) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7135638378482 : Int) * 549755813888 = (3567819189241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082F04AtanValue.hi))) = q11EdgeS000G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082F04.l.lo = N3.frac (4249359676681) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249359676681 : Int) * 2199023255552 = (4249359676681 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.lo) = q11EdgeS000G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082F04.l.hi = N3.frac (4249359676745) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249359676745 : Int) * 2199023255552 = (4249359676745 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082F04LogValue.hi) = q11EdgeS000G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082F04.a.lo = N3.frac (1721936140205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721936140205 : Int) * 1099511627776 = (1721936140205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082F04AtanValue.lo = q11EdgeS000G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082F04.a.hi = N3.frac (1721936140207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721936140207 : Int) * 1099511627776 = (1721936140207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082F04AtanValue.hi = q11EdgeS000G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082F04_exact : edge (q11EdgeS000G018082X + frequencyEdge 4) q11EdgeS000G018082Y = q11EdgeS000G018082F04 := by
  rw [q11EdgeS000G018082F04U_exact]
  exact q11EdgeS000G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
