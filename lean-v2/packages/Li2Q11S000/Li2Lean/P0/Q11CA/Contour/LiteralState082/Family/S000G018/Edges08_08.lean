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
def q11EdgeS000G018082P08U : Rat := ((9248944402086505679 : Rat) / 8001610911236605000)
def q11EdgeS000G018082P08LogArgument : Rat := ((85610554789814352279064001148499251041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082P08AtanArgument : Rat := ((9248944402086505679 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082P08U_exact : q11EdgeS000G018082X - pinnedEdge 8 = q11EdgeS000G018082P08U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (40 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (9248944402086505679 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 8) = N3.frac (9248944402086505679) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P08U = N3.frac (9248944402086505679) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9248944402086505679 : Int) * 8001610911236605000 = (9248944402086505679 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 8) = q11EdgeS000G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P08LogArgument_exact : q11EdgeS000G018082P08U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P08LogArgument := by
  have hBridge1 : q11EdgeS000G018082P08U = N3.frac (9248944402086505679) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9248944402086505679 : Int) * (9248944402086505679 : Int) * (64025777174820692220250291926025000000 : Int) = (85542972552887310035064001148499251041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082P08U * q11EdgeS000G018082P08U) = N3.frac (85542972552887310035064001148499251041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08U ^ 2) = (q11EdgeS000G018082P08U * q11EdgeS000G018082P08U) := pow_two q11EdgeS000G018082P08U
  have hBridge8 : (q11EdgeS000G018082P08U ^ 2) = N3.frac (85542972552887310035064001148499251041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((85542972552887310035064001148499251041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P08U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P08LogArgument = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 = (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P08U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P08AtanArgument_exact : q11EdgeS000G018082P08U / q11EdgeS000G018082Y = q11EdgeS000G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P08U = N3.frac (9248944402086505679) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9248944402086505679 : Int) * 1600322182247321 * (259965838000000000 : Int) = (9248944402086505679 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P08U / q11EdgeS000G018082Y) = N3.frac (9248944402086505679) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P08AtanArgument = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9248944402086505679 : Int) * 259965838000000000 = (9248944402086505679 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P08U / q11EdgeS000G018082Y) = q11EdgeS000G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P08LogK : Int := 1
def q11EdgeS000G018082P08LogDown : Rat := ((91886624229 : Rat) / 137438953472)
def q11EdgeS000G018082P08LogUp : Rat := ((735092993833 : Rat) / 1099511627776)
def q11EdgeS000G018082P08LogY : Rat := ((-45552329243 : Rat) / 229325577701)
theorem q11EdgeS000G018082P08LogK_exact : logRed q11EdgeS000G018082P08LogArgument = q11EdgeS000G018082P08LogK := by
  have hBridge1 : q11EdgeS000G018082P08LogArgument = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21351081562758362117013161360129126561 : Int) * 85610554789814352279064001148499251041 + (-28549094108757905578614755455632593520 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P08LogArgument.num = (85610554789814352279064001148499251041 : Int) ∧ q11EdgeS000G018082P08LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (21351081562758362117013161360129126561) (-28549094108757905578614755455632593520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 85610554789814352279064001148499251041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85610554789814352279064001148499251041 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85610554789814352279064001148499251041 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128051554349641384440500583852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85610554789814352279064001148499251041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P08LogArgument / pow2z (1 : Int)) = N3.frac (85610554789814352279064001148499251041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (128051554349641384440500583852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128051554349641384440500583852049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (85610554789814352279064001148499251041 : Int) * 3 ≤ (4 : Int) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255374553029122480924810331962702246877 rfl
  have hBridge42 : (q11EdgeS000G018082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128051554349641384440500583852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128051554349641384440500583852049999999 rfl
  have hInt45 : (2 : Int) * 128051554349641384440500583852050000000 ≤ (85610554789814352279064001148499251041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728555670160287956190835741397753123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85610554789814352279064001148499251041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G018082P08LogDown_exact : rdn (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK) = q11EdgeS000G018082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogArgument = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128051554349641384440500583852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85610554789814352279064001148499251041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK) = N3.frac (85610554789814352279064001148499251041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128051554349641384440500583852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735092993832 : Int) * 128051554349641384440500583852050000000 ≤ (85610554789814352279064001148499251041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36265035267918851922555561051172514816 rfl
  have hInt18 : (85610554789814352279064001148499251041 : Int) * 1099511627776 < ((735092993832 : Int)+1) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91786519081722532517945022800877485183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK)) = N3.frac (735092993832) 1099511627776 := root129_rdn_cert (735092993832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P08LogDown = N3.frac (91886624229) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735092993832 : Int) * 137438953472 = (91886624229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK)) = q11EdgeS000G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P08LogUp_exact : rup (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK) = q11EdgeS000G018082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogArgument = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128051554349641384440500583852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85610554789814352279064001148499251041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (85610554789814352279064001148499251041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK) = N3.frac (85610554789814352279064001148499251041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128051554349641384440500583852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735092993833 : Int)-1) * 128051554349641384440500583852050000000 < (85610554789814352279064001148499251041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36265035267918851922555561051172514815 rfl
  have hInt18 : (85610554789814352279064001148499251041 : Int) * 1099511627776 ≤ (735092993833 : Int) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91786519081722532517945022800877485184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK)) = N3.frac (735092993833) 1099511627776 := root129_rup_cert (735092993833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P08LogUp = N3.frac (735092993833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735092993833 : Int) * 1099511627776 = (735092993833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P08LogArgument / pow2z q11EdgeS000G018082P08LogK)) = q11EdgeS000G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P08LogY_exact : logCoordinate q11EdgeS000G018082P08LogDown = q11EdgeS000G018082P08LogY := by
  have hBridge1 : q11EdgeS000G018082P08LogDown = N3.frac (91886624229) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91886624229 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45552329243 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P08LogDown - (1 : Rat)) = N3.frac (-45552329243) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91886624229 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229325577701 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P08LogDown + (1 : Rat)) = N3.frac (229325577701) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45552329243 : Int) * 137438953472 * (229325577701 : Int) = (-45552329243 : Int) * 137438953472 * (229325577701 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P08LogDown - (1 : Rat)) / (q11EdgeS000G018082P08LogDown + (1 : Rat))) = N3.frac (-45552329243) (229325577701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P08LogDown = ((q11EdgeS000G018082P08LogDown - (1 : Rat)) / (q11EdgeS000G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P08LogDown = N3.frac (-45552329243) (229325577701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt23 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45552329243 : Int) * 229325577701 = (-45552329243 : Int) * 229325577701 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P08LogDown = q11EdgeS000G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P08LogH0 : Rat := ((1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628 : Rat) / 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465)
def q11EdgeS000G018082P08LogH1 : Rat := ((9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187 : Rat) / 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465)
def q11EdgeS000G018082P08LogH2 : Rat := ((103727904974809907349026316902489945184903057855492168862477970469878368 : Rat) / 503985702638466459078441325266021905292733972313413750211373553808136465)
def q11EdgeS000G018082P08LogH3 : Rat := ((282481319084201167186886600244552504670145281535 : Rat) / 1916651791928208491652942020672360263925729205093)
def q11EdgeS000G018082P08LogH4 : Rat := ((597167558762035329476852 : Rat) / 5206431838201841456094699)
def q11EdgeS000G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P08LogP1 : Rat := ((2075014699462672953049 : Rat) / 52590220587897388445401)
def q11EdgeS000G018082P08LogP2 : Rat := ((4305686002986166958026889995985082158396401 : Rat) / 2765731301483706337161532497362713223558050801)
def q11EdgeS000G018082P08LogP3 : Rat := ((8934361747466978789477268077692746892187072059674444621003576649 : Rat) / 145450419231880651970690137161911083778566802976454184765187172816201)
def q11EdgeS000G018082P08LogP4 : Rat := ((18538931956310994538595128859717618715537865548693387599234439720606902069183849752801 : Rat) / 7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601)
def q11EdgeS000G018082P08LogP5 : Rat := ((38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249 : Rat) / 402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001)
def q11EdgeS000G018082P08LogP6 : Rat := ((79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201 : Rat) / 21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401)
theorem q11EdgeS000G018082P08LogH6_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 6 0 = q11EdgeS000G018082P08LogH6 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P08LogH5_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 5 1 = q11EdgeS000G018082P08LogH5 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52590220587897388445401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH6)) = q11EdgeS000G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 5 0 q11EdgeS000G018082P08LogH6 q11EdgeS000G018082P08LogH5 q11EdgeS000G018082P08LogH6_exact hBridge32
theorem q11EdgeS000G018082P08LogH4_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 4 2 = q11EdgeS000G018082P08LogH4 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH4 = N3.frac (597167558762035329476852) (5206431838201841456094699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578492426466871272899411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (1 : Int) * (578492426466871272899411 : Int) = (2075014699462672953049 : Int) * 52590220587897388445401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH5) = N3.frac (2075014699462672953049) (578492426466871272899411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (578492426466871272899411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5206431838201841456094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 578492426466871272899411 + (2075014699462672953049 : Int) * 9) * (5206431838201841456094699 : Int) = (597167558762035329476852 : Int) * 9 * 578492426466871272899411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH5)) = N3.frac (597167558762035329476852) (5206431838201841456094699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5206431838201841456094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5206431838201841456094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597167558762035329476852 : Int) * 5206431838201841456094699 = (597167558762035329476852 : Int) * 5206431838201841456094699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH5)) = q11EdgeS000G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 4 1 q11EdgeS000G018082P08LogH5 q11EdgeS000G018082P08LogH4 q11EdgeS000G018082P08LogH5_exact hBridge32
theorem q11EdgeS000G018082P08LogH3_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 3 3 = q11EdgeS000G018082P08LogH3 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH3 = N3.frac (282481319084201167186886600244552504670145281535) (1916651791928208491652942020672360263925729205093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH4 = N3.frac (597167558762035329476852) (5206431838201841456094699) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5206431838201841456094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273807398846886927378991717238908609132247029299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (597167558762035329476852 : Int) * (273807398846886927378991717238908609132247029299 : Int) = (1239131462473462829699269000806270791128321748 : Int) * 52590220587897388445401 * 5206431838201841456094699 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH4) = N3.frac (1239131462473462829699269000806270791128321748) (273807398846886927378991717238908609132247029299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273807398846886927378991717238908609132247029299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1916651791928208491652942020672360263925729205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273807398846886927378991717238908609132247029299 + (1239131462473462829699269000806270791128321748 : Int) * 7) * (1916651791928208491652942020672360263925729205093 : Int) = (282481319084201167186886600244552504670145281535 : Int) * 7 * 273807398846886927378991717238908609132247029299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH4)) = N3.frac (282481319084201167186886600244552504670145281535) (1916651791928208491652942020672360263925729205093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1916651791928208491652942020672360263925729205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1916651791928208491652942020672360263925729205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282481319084201167186886600244552504670145281535 : Int) * 1916651791928208491652942020672360263925729205093 = (282481319084201167186886600244552504670145281535 : Int) * 1916651791928208491652942020672360263925729205093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH4)) = q11EdgeS000G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 3 2 q11EdgeS000G018082P08LogH4 q11EdgeS000G018082P08LogH3 q11EdgeS000G018082P08LogH4_exact hBridge32
theorem q11EdgeS000G018082P08LogH2_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 2 4 = q11EdgeS000G018082P08LogH2 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH2 = N3.frac (103727904974809907349026316902489945184903057855492168862477970469878368) (503985702638466459078441325266021905292733972313413750211373553808136465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH3 = N3.frac (282481319084201167186886600244552504670145281535) (1916651791928208491652942020672360263925729205093) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1916651791928208491652942020672360263925729205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100797140527693291815688265053204381058546794462682750042274710761627293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (282481319084201167186886600244552504670145281535 : Int) * (100797140527693291815688265053204381058546794462682750042274710761627293 : Int) = (586152889423323106667610369857112825271252678561883764040651941650215 : Int) * 52590220587897388445401 * 1916651791928208491652942020672360263925729205093 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH3) = N3.frac (586152889423323106667610369857112825271252678561883764040651941650215) (100797140527693291815688265053204381058546794462682750042274710761627293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100797140527693291815688265053204381058546794462682750042274710761627293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503985702638466459078441325266021905292733972313413750211373553808136465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100797140527693291815688265053204381058546794462682750042274710761627293 + (586152889423323106667610369857112825271252678561883764040651941650215 : Int) * 5) * (503985702638466459078441325266021905292733972313413750211373553808136465 : Int) = (103727904974809907349026316902489945184903057855492168862477970469878368 : Int) * 5 * 100797140527693291815688265053204381058546794462682750042274710761627293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH3)) = N3.frac (103727904974809907349026316902489945184903057855492168862477970469878368) (503985702638466459078441325266021905292733972313413750211373553808136465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503985702638466459078441325266021905292733972313413750211373553808136465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503985702638466459078441325266021905292733972313413750211373553808136465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103727904974809907349026316902489945184903057855492168862477970469878368 : Int) * 503985702638466459078441325266021905292733972313413750211373553808136465 = (103727904974809907349026316902489945184903057855492168862477970469878368 : Int) * 503985702638466459078441325266021905292733972313413750211373553808136465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH3)) = q11EdgeS000G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 2 3 q11EdgeS000G018082P08LogH3 q11EdgeS000G018082P08LogH2 q11EdgeS000G018082P08LogH3_exact hBridge32
theorem q11EdgeS000G018082P08LogH1_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 1 5 = q11EdgeS000G018082P08LogH1 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH1 = N3.frac (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187) (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH2 = N3.frac (103727904974809907349026316902489945184903057855492168862477970469878368) (503985702638466459078441325266021905292733972313413750211373553808136465) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503985702638466459078441325266021905292733972313413750211373553808136465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (103727904974809907349026316902489945184903057855492168862477970469878368 : Int) * (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) = (215236927567197878588339088701094879134469243459922904379822557159582000111138074626404744032 : Int) * 52590220587897388445401 * 503985702638466459078441325266021905292733972313413750211373553808136465 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH2) = N3.frac (215236927567197878588339088701094879134469243459922904379822557159582000111138074626404744032) (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 + (215236927567197878588339088701094879134469243459922904379822557159582000111138074626404744032 : Int) * 3) * (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) = (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187 : Int) * 3 * 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH2)) = N3.frac (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187) (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187 : Int) * 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 = (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187 : Int) * 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH2)) = q11EdgeS000G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 1 4 q11EdgeS000G018082P08LogH2 q11EdgeS000G018082P08LogH1 q11EdgeS000G018082P08LogH2_exact hBridge32
theorem q11EdgeS000G018082P08LogH0_exact : hsum (q11EdgeS000G018082P08LogY ^ 2) 0 6 = q11EdgeS000G018082P08LogH0 := by
  have hBridge1 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt2 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge6 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge8 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P08LogH0 = N3.frac (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628) (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P08LogH1 = N3.frac (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187) (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465) := rfl
  have hInt19 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2075014699462672953049 : Int) * (9050143352535001192098706459211692245572326574336402376329971494449412806227529128210141293187 : Int) * (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) = (18779180488754522936021484623431549205603379629263873532924861830228817415023863214888027663377544159661364994577163 : Int) * 52590220587897388445401 * 26504719274903409940531102111531792099313571992629438415850446811869492418349173160751209647465 := rfl
  have hBridge23 : ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH1) = N3.frac (18779180488754522936021484623431549205603379629263873532924861830228817415023863214888027663377544159661364994577163) (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 + (18779180488754522936021484623431549205603379629263873532924861830228817415023863214888027663377544159661364994577163 : Int) * 1) * (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) = (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628 : Int) * 1 * 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH1)) = N3.frac (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628) (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628 : Int) * 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 = (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628 : Int) * 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P08LogY ^ 2) * q11EdgeS000G018082P08LogH1)) = q11EdgeS000G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 0 5 q11EdgeS000G018082P08LogH1 q11EdgeS000G018082P08LogH0 q11EdgeS000G018082P08LogH1_exact hBridge32
theorem q11EdgeS000G018082P08LogP0_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P08LogP0 := by
  have hBridge1 : q11EdgeS000G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P08LogP1_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P08LogP1 := by
  have hBridge1 : q11EdgeS000G018082P08LogP1 = N3.frac (2075014699462672953049) (52590220587897388445401) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2075014699462672953049 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 1 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP0 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2075014699462672953049 : Int) * 52590220587897388445401 = (2075014699462672953049 : Int) * 52590220587897388445401 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP0 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 0 q11EdgeS000G018082P08LogP0 q11EdgeS000G018082P08LogP1 q11EdgeS000G018082P08LogP0_exact hBridge19
theorem q11EdgeS000G018082P08LogP2_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P08LogP2 := by
  have hBridge1 : q11EdgeS000G018082P08LogP2 = N3.frac (4305686002986166958026889995985082158396401) (2765731301483706337161532497362713223558050801) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP1 = N3.frac (2075014699462672953049) (52590220587897388445401) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2765731301483706337161532497362713223558050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2075014699462672953049 : Int) * (2075014699462672953049 : Int) * (2765731301483706337161532497362713223558050801 : Int) = (4305686002986166958026889995985082158396401 : Int) * 52590220587897388445401 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP1 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (4305686002986166958026889995985082158396401) (2765731301483706337161532497362713223558050801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2765731301483706337161532497362713223558050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2765731301483706337161532497362713223558050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4305686002986166958026889995985082158396401 : Int) * 2765731301483706337161532497362713223558050801 = (4305686002986166958026889995985082158396401 : Int) * 2765731301483706337161532497362713223558050801 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP1 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 1 q11EdgeS000G018082P08LogP1 q11EdgeS000G018082P08LogP2 q11EdgeS000G018082P08LogP1_exact hBridge19
theorem q11EdgeS000G018082P08LogP3_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P08LogP3 := by
  have hBridge1 : q11EdgeS000G018082P08LogP3 = N3.frac (8934361747466978789477268077692746892187072059674444621003576649) (145450419231880651970690137161911083778566802976454184765187172816201) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP2 = N3.frac (4305686002986166958026889995985082158396401) (2765731301483706337161532497362713223558050801) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (2765731301483706337161532497362713223558050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145450419231880651970690137161911083778566802976454184765187172816201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4305686002986166958026889995985082158396401 : Int) * (2075014699462672953049 : Int) * (145450419231880651970690137161911083778566802976454184765187172816201 : Int) = (8934361747466978789477268077692746892187072059674444621003576649 : Int) * 2765731301483706337161532497362713223558050801 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP2 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (8934361747466978789477268077692746892187072059674444621003576649) (145450419231880651970690137161911083778566802976454184765187172816201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145450419231880651970690137161911083778566802976454184765187172816201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145450419231880651970690137161911083778566802976454184765187172816201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8934361747466978789477268077692746892187072059674444621003576649 : Int) * 145450419231880651970690137161911083778566802976454184765187172816201 = (8934361747466978789477268077692746892187072059674444621003576649 : Int) * 145450419231880651970690137161911083778566802976454184765187172816201 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP2 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 2 q11EdgeS000G018082P08LogP2 q11EdgeS000G018082P08LogP3 q11EdgeS000G018082P08LogP2_exact hBridge19
theorem q11EdgeS000G018082P08LogP4_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P08LogP4 := by
  have hBridge1 : q11EdgeS000G018082P08LogP4 = N3.frac (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801) (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP3 = N3.frac (8934361747466978789477268077692746892187072059674444621003576649) (145450419231880651970690137161911083778566802976454184765187172816201) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (145450419231880651970690137161911083778566802976454184765187172816201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8934361747466978789477268077692746892187072059674444621003576649 : Int) * (2075014699462672953049 : Int) * (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 : Int) = (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801 : Int) * 145450419231880651970690137161911083778566802976454184765187172816201 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP3 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801) (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801 : Int) * 7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 = (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801 : Int) * 7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP3 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 3 q11EdgeS000G018082P08LogP3 q11EdgeS000G018082P08LogP4 q11EdgeS000G018082P08LogP3_exact hBridge19
theorem q11EdgeS000G018082P08LogP5_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P08LogP5 := by
  have hBridge1 : q11EdgeS000G018082P08LogP5 = N3.frac (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249) (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP4 = N3.frac (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801) (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18538931956310994538595128859717618715537865548693387599234439720606902069183849752801 : Int) * (2075014699462672953049 : Int) * (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 : Int) = (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249 : Int) * 7649269632006756115593391662779737979599876476949332876147315097220632732568303942496741601 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP4 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249) (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249 : Int) * 402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 = (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249 : Int) * 402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP4 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 4 q11EdgeS000G018082P08LogP4 q11EdgeS000G018082P08LogP5 q11EdgeS000G018082P08LogP4_exact hBridge19
theorem q11EdgeS000G018082P08LogP6_exact : (q11EdgeS000G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P08LogP6 := by
  have hBridge1 : q11EdgeS000G018082P08LogP6 = N3.frac (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201) (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401) := rfl
  have hBridge2 : q11EdgeS000G018082P08LogP5 = N3.frac (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249) (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001) := rfl
  have hBridge3 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hInt4 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge8 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge10 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge9.trans hBridge8
  have hInt11 : (402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38468556321683601877494497689111087297350805415996614066308073911286129751606181049310431688325767329240249 : Int) * (2075014699462672953049 : Int) * (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 : Int) = (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201 : Int) * 402276777283539985776887360167574441140110033420513086582739642311398325182834604164146449182333950030829393827001 * 52590220587897388445401 := rfl
  have hBridge15 : (q11EdgeS000G018082P08LogP5 * (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201) (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201 : Int) * 21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 = (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201 : Int) * 21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 := rfl
  have hBridge19 : (q11EdgeS000G018082P08LogP5 * (q11EdgeS000G018082P08LogY ^ 2)) = q11EdgeS000G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08LogY ^ 2) 5 q11EdgeS000G018082P08LogP5 q11EdgeS000G018082P08LogP6 q11EdgeS000G018082P08LogP5_exact hBridge19
def q11EdgeS000G018082P08LogPositive : QI := ⟨((319433204537 : Rat) / 1099511627776), ((319433207971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P08LogPositive_exact : logPos q11EdgeS000G018082P08LogArgument q11EdgeS000G018082P08LogK = q11EdgeS000G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P08LogArgument q11EdgeS000G018082P08LogK q11EdgeS000G018082P08LogDown q11EdgeS000G018082P08LogUp q11EdgeS000G018082P08LogY q11EdgeS000G018082P08LogH0 q11EdgeS000G018082P08LogP6 q11EdgeS000G018082P08LogPositive
    q11EdgeS000G018082P08LogDown_exact q11EdgeS000G018082P08LogUp_exact q11EdgeS000G018082P08LogY_exact q11EdgeS000G018082P08LogH0_exact q11EdgeS000G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08LogDown = N3.frac (91886624229) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G018082P08LogUp = N3.frac (735092993833) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P08LogY = N3.frac (-45552329243) (229325577701) := rfl
  have hBridge7 : q11EdgeS000G018082P08LogH0 = N3.frac (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628) (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465) := rfl
  have hBridge8 : q11EdgeS000G018082P08LogP6 = N3.frac (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201) (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91886624229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91886624228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229325577701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229325577700 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45552329243 : Int) * 1 < (0 : Int) * 229325577701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45552329242 rfl
  have hBridge16 : q11EdgeS000G018082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P08LogY) = N3.frac (45552329243) (229325577701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45552329243) (229325577701))
  have hInt18 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45552329243 : Int) * (1412668213776220573652936187604076987756084645431341718542117722439224014173545766643655474080164681016485214605135628 : Int) * (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) = (-64350327585055107895228880431410130275384847545265393714271984455016821351065455302880641212358914125323006406334650365325569604 : Int) * 229325577701 * 1393889033287466050716914702980645438550481265802077845009192860608995196758521903428767446416787136856823849610558465 := rfl
  have hBridge22 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0) = N3.frac (-64350327585055107895228880431410130275384847545265393714271984455016821351065455302880641212358914125323006406334650365325569604) (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64350327585055107895228880431410130275384847545265393714271984455016821351065455302880641212358914125323006406334650365325569604 : Int) * (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) = (-128700655170110215790457760862820260550769695090530787428543968910033642702130910605761282424717828250646012812669300730651139208 : Int) * 1 * 319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) = N3.frac (-128700655170110215790457760862820260550769695090530787428543968910033642702130910605761282424717828250646012812669300730651139208) (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4851571664821863198334273815925904217591588920912924326483805218117228000010426166757424043770018528272725921975626860326088521770648977600079130101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45552329243 : Int) * (79822819834601206875950209268626258364945038089354313418137150361741069682930153838344198204277152822986158726358522850418069201 : Int) * (4851571664821863198334273815925904217591588920912924326483805218117228000010426166757424043770018528272725921975626860326088521770648977600079130101 : Int) = (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 229325577701 * 21155824454729837028028749097087199743679100829620390075023824209218177304960989484307589533593098798674182182936468312418654613328072401 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) = N3.frac (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843) (4851571664821863198334273815925904217591588920912924326483805218117228000010426166757424043770018528272725921975626860326088521770648977600079130101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229325577701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45552329243 : Int) * (-45552329243 : Int) * (52590220587897388445401 : Int) = (2075014699462672953049 : Int) * 229325577701 * 229325577701 := rfl
  have hBridge37 : (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) = N3.frac (2075014699462672953049) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P08LogY ^ 2) = (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogY) := pow_two q11EdgeS000G018082P08LogY
  have hBridge39 : (q11EdgeS000G018082P08LogY ^ 2) = N3.frac (2075014699462672953049) (52590220587897388445401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52590220587897388445401 - (2075014699462672953049 : Int) * 1) * (52590220587897388445401 : Int) = (50515205888434715492352 : Int) * 1 * 52590220587897388445401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2)) = N3.frac (50515205888434715492352) (52590220587897388445401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4851571664821863198334273815925904217591588920912924326483805218117228000010426166757424043770018528272725921975626860326088521770648977600079130101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52590220587897388445401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4660146673493367028190921607053896947937472242760204631971068272767404530814645888849320158138748368820610942344663689538185143794623233076339146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50515205888434715492352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 52590220587897388445401 * (4660146673493367028190921607053896947937472242760204631971068272767404530814645888849320158138748368820610942344663689538185143794623233076339146752 : Int) = (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 4851571664821863198334273815925904217591588920912924326483805218117228000010426166757424043770018528272725921975626860326088521770648977600079130101 * (50515205888434715492352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))) = N3.frac (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843) (4660146673493367028190921607053896947937472242760204631971068272767404530814645888849320158138748368820610942344663689538185143794623233076339146752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4660146673493367028190921607053896947937472242760204631971068272767404530814645888849320158138748368820610942344663689538185143794623233076339146752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * (2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 : Int) = (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 1 * 4660146673493367028190921607053896947937472242760204631971068272767404530814645888849320158138748368820610942344663689538185143794623233076339146752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2)))) = N3.frac (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843) (2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G018082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G018082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G018082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735092993833 : Int) * 137438953472 - (91886624229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735092993832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91886624229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (735092993832 : Int) = (1 : Int) * 1099511627776 * (91886624229 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) / q11EdgeS000G018082P08LogDown) = N3.frac (1) (735092993832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128700655170110215790457760862820260550769695090530787428543968910033642702130910605761282424717828250646012812669300730651139208 : Int) * 2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 - (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965) * (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) = (-1083556686515472816423937833084678796102637620192834620607070669848340637758701592793024327423693618790669373048817299113482887320022021352283888183201 : Int) * 319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 * 2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) = N3.frac (-1083556686515472816423937833084678796102637620192834620607070669848340637758701592793024327423693618790669373048817299113482887320022021352283888183201) (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1083556686515472816423937833084678796102637620192834620607070669848340637758701592793024327423693618790669373048817299113482887320022021352283888183201 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) * (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Int) = (74564462733010708124115958960293231379778460005033038608172559927316228203010287408335703847196440756843256035319675448518907162237152530786595088029722851680687151 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogK : Rat) * L2.lo)) = N3.frac (74564462733010708124115958960293231379778460005033038608172559927316228203010287408335703847196440756843256035319675448518907162237152530786595088029722851680687151) (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128700655170110215790457760862820260550769695090530787428543968910033642702130910605761282424717828250646012812669300730651139208 : Int) * 2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 + (3636115370210424979218439391079213551355159224645443338105196201007825756911839984616895114560082236215292400734940975341382728440309944843 : Int) * 319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965) * (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) = (-1083556678116046311237856131090083802709654316562416811676096558825337413430624094326673962958665904156879407391491853415769234281427918655167915595871 : Int) * 319654407809736571283081429473377341817439612331639236932906292414882590173782198098664227351912272584036878635936063855360788965 * 2330073336746683514095460803526948473968736121380102315985534136383702265407322944424660079069374184410305471172331844769092571897311616538169573376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) = N3.frac (-1083556678116046311237856131090083802709654316562416811676096558825337413430624094326673962958665904156879407391491853415769234281427918655167915595871) (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735092993832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1083556678116046311237856131090083802709654316562416811676096558825337413430624094326673962958665904156879407391491853415769234281427918655167915595871 : Int) * 735092993832 + (1 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) * (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) = (-1083556678112385230631015956252654449382472753400354634776311735282144805771545338090737521632103887522848549007999917934704523655812605954140095092831 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 * 735092993832 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) / q11EdgeS000G018082P08LogDown)) = N3.frac (-1083556678112385230631015956252654449382472753400354634776311735282144805771545338090737521632103887522848549007999917934704523655812605954140095092831) (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1083556678112385230631015956252654449382472753400354634776311735282144805771545338090737521632103887522848549007999917934704523655812605954140095092831 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280) * (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Int) = (74564463534391589032663657127709495549370852356236347793028290440544630356227559845413224399653791417990498241143812979968441243068056411750120384327882919916235729 : Int) * 2691234703942419458780257228073625487433890220194018174963291927523176116545458000810482391325127182993902819204043280708301920541394917101585857249280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) / q11EdgeS000G018082P08LogDown)) + ((q11EdgeS000G018082P08LogK : Rat) * L2.hi)) = N3.frac (74564463534391589032663657127709495549370852356236347793028290440544630356227559845413224399653791417990498241143812979968441243068056411750120384327882919916235729) (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319433204537 : Int) * 256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 ≤ (74564462733010708124115958960293231379778460005033038608172559927316228203010287408335703847196440756843256035319675448518907162237152530786595088029722851680687151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183795223648795040483898248221980127915789504166746585137513882692916129960608939045031683012344803505620658432231803257980306358281598578699449321576946778217906176 rfl
  have hInt115 : (74564462733010708124115958960293231379778460005033038608172559927316228203010287408335703847196440756843256035319675448518907162237152530786595088029722851680687151 : Int) * 1099511627776 < ((319433204537 : Int)+1) * 256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72860918008311307437497742919684900411569716356517172087836681073866260304422684872593972288284543627434343704384262788572534879873281668567878678423053221782093823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogK : Rat) * L2.lo))) = N3.frac (319433204537) 1099511627776 := root129_rdn_cert (319433204537 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319433207971 : Int)-1) * 256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 < (74564463534391589032663657127709495549370852356236347793028290440544630356227559845413224399653791417990498241143812979968441243068056411750120384327882919916235729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210857751124784030525249440171294116589187801960803974830380823688436922797007188766633458206230173066824608224648675453251420536179147526105108981048195963320008703 rfl
  have hInt119 : (74564463534391589032663657127709495549370852356236347793028290440544630356227559845413224399653791417990498241143812979968441243068056411750120384327882919916235729 : Int) * 1099511627776 ≤ (319433207971 : Int) * 256656141657106347921395991141665028327359220523263757225350563766782390265031623917625655300629347133055002136616066046552841238154880247267328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45798390532322317396146550970370911738171418562459782394969740078345467468024435150992197094399174066230393911967390593301420701975732721162219018951804036679991296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) / q11EdgeS000G018082P08LogDown)) + ((q11EdgeS000G018082P08LogK : Rat) * L2.hi))) = N3.frac (319433207971) 1099511627776 := root129_rup_cert (319433207971 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P08LogPositive.lo = N3.frac (319433204537) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G018082P08LogPositive.hi = N3.frac (319433207971) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319433204537 : Int) * 1099511627776 = (319433204537 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogK : Rat) * L2.lo))) = q11EdgeS000G018082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319433207971 : Int) * 1099511627776 = (319433207971 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P08LogY * q11EdgeS000G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P08LogY) * q11EdgeS000G018082P08LogP6) / ((1 : Rat) - (q11EdgeS000G018082P08LogY ^ 2))))) + ((q11EdgeS000G018082P08LogUp - q11EdgeS000G018082P08LogDown) / q11EdgeS000G018082P08LogDown)) + ((q11EdgeS000G018082P08LogK : Rat) * L2.hi))) = q11EdgeS000G018082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P08LogValue : QI := ⟨((319433204537 : Rat) / 1099511627776), ((319433207971 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P08LogValue_exact : logI q11EdgeS000G018082P08LogArgument = q11EdgeS000G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P08LogArgument q11EdgeS000G018082P08LogK q11EdgeS000G018082P08LogPositive q11EdgeS000G018082P08LogValue q11EdgeS000G018082P08LogK_exact q11EdgeS000G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08LogArgument = N3.frac (85610554789814352279064001148499251041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (85610554789814352279064001148499251041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85610554789814352279064001148499251040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P08LogPositive.lo = N3.frac (319433204537) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082P08LogPositive.hi = N3.frac (319433207971) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P08LogValue.lo = N3.frac (319433204537) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082P08LogValue.hi = N3.frac (319433207971) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319433204537 : Int) * 1099511627776 = (319433204537 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082P08LogPositive.lo = q11EdgeS000G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319433207971 : Int) * 1099511627776 = (319433207971 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P08LogPositive.hi = q11EdgeS000G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P08AtanMagnitude : Rat := ((9248944402086505679 : Rat) / 259965838000000000)
def q11EdgeS000G018082P08AtanReduced : Rat := ((259965838000000000 : Rat) / 9248944402086505679)
def q11EdgeS000G018082P08AtanRatio : Rat := ((259965838000000000 : Rat) / 9248944402086505679)
def q11EdgeS000G018082P08AtanDown : Rat := ((15452328897 : Rat) / 549755813888)
def q11EdgeS000G018082P08AtanUp : Rat := ((30904657795 : Rat) / 1099511627776)
def q11EdgeS000G018082P08AtanIndex : Nat := 0
theorem q11EdgeS000G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P08AtanArgument = q11EdgeS000G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P08AtanArgument = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (9248944402086505679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9248944402086505679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P08AtanMagnitude = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9248944402086505679 : Int) * 259965838000000000 = (9248944402086505679 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P08AtanArgument = q11EdgeS000G018082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P08AtanMagnitude = q11EdgeS000G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P08AtanMagnitude = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (9248944402086505679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8988978564086505678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (9248944402086505679 : Int) = (259965838000000000 : Int) * 1 * (9248944402086505679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P08AtanMagnitude) = N3.frac (259965838000000000) (9248944402086505679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P08AtanReduced = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hInt14 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 9248944402086505679 = (259965838000000000 : Int) * 9248944402086505679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P08AtanMagnitude) = q11EdgeS000G018082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P08AtanIndex_exact : atIdx q11EdgeS000G018082P08AtanReduced = q11EdgeS000G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P08AtanReduced = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9248944402086505679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9248944402086505678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 9248944402086505679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7169217698086505678 rfl
  have hBridge13 : q11EdgeS000G018082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P08AtanIndex]
theorem q11EdgeS000G018082P08AtanRatio_exact : (q11EdgeS000G018082P08AtanReduced - (q11EdgeS000G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P08AtanReduced * ((q11EdgeS000G018082P08AtanIndex : Rat) / 4)) = q11EdgeS000G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P08AtanReduced = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 9248944402086505679) * (9248944402086505679 : Int) = (259965838000000000 : Int) * 9248944402086505679 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P08AtanReduced - ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (9248944402086505679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9248944402086505679 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P08AtanReduced * ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P08AtanReduced * ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (9248944402086505679 : Int) = (259965838000000000 : Int) * 9248944402086505679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P08AtanReduced - ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P08AtanReduced * ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (9248944402086505679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P08AtanRatio = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hInt35 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9248944402086505679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 9248944402086505679 = (259965838000000000 : Int) * 9248944402086505679 := rfl
  have hBridge38 : ((q11EdgeS000G018082P08AtanReduced - ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P08AtanReduced * ((q11EdgeS000G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P08AtanDown_exact : rdn q11EdgeS000G018082P08AtanRatio = q11EdgeS000G018082P08AtanDown := by
  have hBridge1 : q11EdgeS000G018082P08AtanRatio = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hInt2 : 0 < (9248944402086505679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30904657794 : Int) * 9248944402086505679 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3316518693267387874 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((30904657794 : Int)+1) * 9248944402086505679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5932425708819117804 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P08AtanRatio) = N3.frac (30904657794) 1099511627776 := root129_rdn_cert (30904657794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30904657794 : Int) * 549755813888 = (15452328897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P08AtanRatio) = q11EdgeS000G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P08AtanUp_exact : rup q11EdgeS000G018082P08AtanRatio = q11EdgeS000G018082P08AtanUp := by
  have hBridge1 : q11EdgeS000G018082P08AtanRatio = N3.frac (259965838000000000) (9248944402086505679) := rfl
  have hInt2 : 0 < (9248944402086505679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30904657795 : Int)-1) * 9248944402086505679 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316518693267387873 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (30904657795 : Int) * 9248944402086505679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5932425708819117805 rfl
  have hBridge5 : (rup q11EdgeS000G018082P08AtanRatio) = N3.frac (30904657795) 1099511627776 := root129_rup_cert (30904657795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P08AtanUp = N3.frac (30904657795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30904657795 : Int) * 1099511627776 = (30904657795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P08AtanRatio) = q11EdgeS000G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P08AtanH0 : Rat := ((970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G018082P08AtanH1 : Rat := ((3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G018082P08AtanH2 : Rat := ((2124539029559583572807525718174007253336826833673233001142917437274291293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G018082P08AtanH3 : Rat := ((1004165361765282477489286637156791393646793050375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G018082P08AtanH4 : Rat := ((3322397033725160679312503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P08AtanP1 : Rat := ((238774468341061236609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082P08AtanP2 : Rat := ((57013246731556454769794965141260281818881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082P08AtanP3 : Rat := ((13613307676725139732982527197765215873293663216191393624614529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082P08AtanP4 : Rat := ((3250510302873332772531233949671260998910629869208641633213738687879682001688092161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082P08AtanP5 : Rat := ((776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082P08AtanP6 : Rat := ((185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082P08AtanH6_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 6 0 = q11EdgeS000G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P08AtanH5_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 5 1 = q11EdgeS000G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238774468341061236609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH6)) = q11EdgeS000G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 5 0 q11EdgeS000G018082P08AtanH6 q11EdgeS000G018082P08AtanH5 q11EdgeS000G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5a4e6c770a83a2f : q11EdgeS000G018082P08AtanH4 = N3.frac (3322397033725160679312503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanH4_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 4 2 = q11EdgeS000G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH4 = N3.frac (3322397033725160679312503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5a4e6c770a83a2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238774468341061236609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238774468341061236609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH5) = N3.frac (-238774468341061236609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238774468341061236609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322397033725160679312503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH5)) = N3.frac (3322397033725160679312503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322397033725160679312503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322397033725160679312503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH5)) = q11EdgeS000G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 4 1 q11EdgeS000G018082P08AtanH5 q11EdgeS000G018082P08AtanH4 q11EdgeS000G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_949edf78b375ca32 : q11EdgeS000G018082P08AtanH3 = N3.frac (1004165361765282477489286637156791393646793050375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanH3_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 3 3 = q11EdgeS000G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH3 = N3.frac (1004165361765282477489286637156791393646793050375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_949edf78b375ca32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH4 = N3.frac (3322397033725160679312503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5a4e6c770a83a2f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238774468341061236609 : Int) * (3322397033725160679312503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-88144842816182682249526476521883195237224703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH4) = N3.frac (-88144842816182682249526476521883195237224703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-88144842816182682249526476521883195237224703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004165361765282477489286637156791393646793050375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH4)) = N3.frac (1004165361765282477489286637156791393646793050375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004165361765282477489286637156791393646793050375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004165361765282477489286637156791393646793050375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH4)) = q11EdgeS000G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 3 2 q11EdgeS000G018082P08AtanH4 q11EdgeS000G018082P08AtanH3 q11EdgeS000G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84f6975cd82d4b73 : q11EdgeS000G018082P08AtanH2 = N3.frac (2124539029559583572807525718174007253336826833673233001142917437274291293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanH2_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 2 4 = q11EdgeS000G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH2 = N3.frac (2124539029559583572807525718174007253336826833673233001142917437274291293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84f6975cd82d4b73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH3 = N3.frac (1004165361765282477489286637156791393646793050375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_949edf78b375ca32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-238774468341061236609 : Int) * (1004165361765282477489286637156791393646793050375 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-239769050382014744475817481463317203622945951049211569428004731178375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH3) = N3.frac (-239769050382014744475817481463317203622945951049211569428004731178375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-239769050382014744475817481463317203622945951049211569428004731178375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124539029559583572807525718174007253336826833673233001142917437274291293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH3)) = N3.frac (2124539029559583572807525718174007253336826833673233001142917437274291293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124539029559583572807525718174007253336826833673233001142917437274291293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124539029559583572807525718174007253336826833673233001142917437274291293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH3)) = q11EdgeS000G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 2 3 q11EdgeS000G018082P08AtanH3 q11EdgeS000G018082P08AtanH2 q11EdgeS000G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d59b4c60bea3452 : q11EdgeS000G018082P08AtanH1 = N3.frac (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanH1_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 1 5 = q11EdgeS000G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH1 = N3.frac (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d59b4c60bea3452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH2 = N3.frac (2124539029559583572807525718174007253336826833673233001142917437274291293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84f6975cd82d4b73
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238774468341061236609 : Int) * (2124539029559583572807525718174007253336826833673233001142917437274291293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-507285677252923750544332597742133620725639791282444397180630312245884005061866102714661545437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH2) = N3.frac (-507285677252923750544332597742133620725639791282444397180630312245884005061866102714661545437) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-507285677252923750544332597742133620725639791282444397180630312245884005061866102714661545437 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH2)) = N3.frac (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH2)) = q11EdgeS000G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 1 4 q11EdgeS000G018082P08AtanH2 q11EdgeS000G018082P08AtanH1 q11EdgeS000G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_964d7dced582d89b : q11EdgeS000G018082P08AtanH0 = N3.frac (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanH0_exact : hsum (-q11EdgeS000G018082P08AtanDown ^ 2) 0 6 = q11EdgeS000G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge8 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (-238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P08AtanH0 = N3.frac (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_964d7dced582d89b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P08AtanH1 = N3.frac (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0d59b4c60bea3452
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-238774468341061236609 : Int) * (3210802396208672407350255115000826583989546678701587496611626152077147482459605853874826341420649 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-255552545034310402269802213069885392555390248853591492075395023720960599305222644528530569226128485163261928595779747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH1) = N3.frac (-255552545034310402269802213069885392555390248853591492075395023720960599305222644528530569226128485163261928595779747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-255552545034310402269802213069885392555390248853591492075395023720960599305222644528530569226128485163261928595779747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH1)) = N3.frac (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P08AtanDown ^ 2)) * q11EdgeS000G018082P08AtanH1)) = q11EdgeS000G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P08AtanDown ^ 2) 0 5 q11EdgeS000G018082P08AtanH1 q11EdgeS000G018082P08AtanH0 q11EdgeS000G018082P08AtanH1_exact hBridge33
theorem q11EdgeS000G018082P08AtanP0_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5c8c6c15c8f3501 : q11EdgeS000G018082P08AtanP1 = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP1_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP1 = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5c8c6c15c8f3501
  have hBridge2 : q11EdgeS000G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP0 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238774468341061236609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238774468341061236609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP0 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 0 q11EdgeS000G018082P08AtanP0 q11EdgeS000G018082P08AtanP1 q11EdgeS000G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f7893f2c73f484d : q11EdgeS000G018082P08AtanP2 = N3.frac (57013246731556454769794965141260281818881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP2_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP2 = N3.frac (57013246731556454769794965141260281818881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f7893f2c73f484d
  have hBridge2 : q11EdgeS000G018082P08AtanP1 = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5c8c6c15c8f3501
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238774468341061236609 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57013246731556454769794965141260281818881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP1 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (57013246731556454769794965141260281818881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57013246731556454769794965141260281818881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57013246731556454769794965141260281818881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP1 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 1 q11EdgeS000G018082P08AtanP1 q11EdgeS000G018082P08AtanP2 q11EdgeS000G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_284a8f4a0458e00d : q11EdgeS000G018082P08AtanP3 = N3.frac (13613307676725139732982527197765215873293663216191393624614529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP3_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP3 = N3.frac (13613307676725139732982527197765215873293663216191393624614529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_284a8f4a0458e00d
  have hBridge2 : q11EdgeS000G018082P08AtanP2 = N3.frac (57013246731556454769794965141260281818881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f7893f2c73f484d
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57013246731556454769794965141260281818881 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13613307676725139732982527197765215873293663216191393624614529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP2 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (13613307676725139732982527197765215873293663216191393624614529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13613307676725139732982527197765215873293663216191393624614529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13613307676725139732982527197765215873293663216191393624614529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP2 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 2 q11EdgeS000G018082P08AtanP2 q11EdgeS000G018082P08AtanP3 q11EdgeS000G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd8dea56f60e8f26 : q11EdgeS000G018082P08AtanP4 = N3.frac (3250510302873332772531233949671260998910629869208641633213738687879682001688092161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP4_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP4 = N3.frac (3250510302873332772531233949671260998910629869208641633213738687879682001688092161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd8dea56f60e8f26
  have hBridge2 : q11EdgeS000G018082P08AtanP3 = N3.frac (13613307676725139732982527197765215873293663216191393624614529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_284a8f4a0458e00d
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13613307676725139732982527197765215873293663216191393624614529 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3250510302873332772531233949671260998910629869208641633213738687879682001688092161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP3 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (3250510302873332772531233949671260998910629869208641633213738687879682001688092161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3250510302873332772531233949671260998910629869208641633213738687879682001688092161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3250510302873332772531233949671260998910629869208641633213738687879682001688092161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP3 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 3 q11EdgeS000G018082P08AtanP3 q11EdgeS000G018082P08AtanP4 q11EdgeS000G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_deb7f4290f4c1fe5 : q11EdgeS000G018082P08AtanP5 = N3.frac (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP5_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP5 = N3.frac (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_deb7f4290f4c1fe5
  have hBridge2 : q11EdgeS000G018082P08AtanP4 = N3.frac (3250510302873332772531233949671260998910629869208641633213738687879682001688092161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd8dea56f60e8f26
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3250510302873332772531233949671260998910629869208641633213738687879682001688092161 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP4 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP4 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 4 q11EdgeS000G018082P08AtanP4 q11EdgeS000G018082P08AtanP5 q11EdgeS000G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_432cbbdc746172ef : q11EdgeS000G018082P08AtanP6 = N3.frac (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanP6_exact : (q11EdgeS000G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P08AtanP6 = N3.frac (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_432cbbdc746172ef
  have hBridge2 : q11EdgeS000G018082P08AtanP5 = N3.frac (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_deb7f4290f4c1fe5
  have hBridge3 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15452328897 : Int) * (15452328897 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238774468341061236609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P08AtanDown ^ 2) = (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanDown) := pow_two q11EdgeS000G018082P08AtanDown
  have hBridge10 : (q11EdgeS000G018082P08AtanDown ^ 2) = N3.frac (238774468341061236609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776138869405721967656384401004963277855597771882055012040652833142488241658678731379166485940619122049 : Int) * (238774468341061236609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P08AtanP5 * (q11EdgeS000G018082P08AtanDown ^ 2)) = N3.frac (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P08AtanP5 * (q11EdgeS000G018082P08AtanDown ^ 2)) = q11EdgeS000G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P08AtanDown ^ 2) 5 q11EdgeS000G018082P08AtanP5 q11EdgeS000G018082P08AtanP6 q11EdgeS000G018082P08AtanP5_exact hBridge19
def q11EdgeS000G018082P08AtanSeries : QI := ⟨((58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Rat) / (5005 * 2 ^ 507)), ((58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082P08AtanShifted : QI := ⟨((58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Rat) / (5005 * 2 ^ 507)), ((58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082P08AtanPositive : QI := ⟨((61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G018082P08AtanValue : QI := ⟨((848106151575 : Rat) / 549755813888), ((106013268947 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_fa64fb3bee181a1e : q11EdgeS000G018082P08AtanSeries.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_310279f3c490ceba : q11EdgeS000G018082P08AtanSeries.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanSeries_exact : atser q11EdgeS000G018082P08AtanRatio = q11EdgeS000G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P08AtanRatio q11EdgeS000G018082P08AtanDown q11EdgeS000G018082P08AtanUp q11EdgeS000G018082P08AtanH0 q11EdgeS000G018082P08AtanP6 q11EdgeS000G018082P08AtanSeries
    q11EdgeS000G018082P08AtanDown_exact q11EdgeS000G018082P08AtanUp_exact q11EdgeS000G018082P08AtanH0_exact q11EdgeS000G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08AtanDown = N3.frac (15452328897) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P08AtanUp = N3.frac (30904657795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P08AtanH0 = N3.frac (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_964d7dced582d89b
  have hBridge7 : q11EdgeS000G018082P08AtanP6 = N3.frac (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_432cbbdc746172ef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15452328897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15452328897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15452328897 : Int) * (970609880134125657388285745854468758764609385375415014406170554456893623850386046820718989951138192904312051752564166493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (14998183098510256131490129379960205557642095626553934620476140553744769484678368715893391026738625316255661473201506763746503048221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) = N3.frac (14998183098510256131490129379960205557642095626553934620476140553744769484678368715893391026738625316255661473201506763746503048221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15452328897 : Int) * (185322145901183621562893083382781937430117056695187286057739246309041837949542830867326381385126664212473615241103837891841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) = N3.frac (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat)) = N3.frac (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14998183098510256131490129379960205557642095626553934620476140553744769484678368715893391026738625316255661473201506763746503048221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) - ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat))) = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14998183098510256131490129379960205557642095626553934620476140553744769484678368715893391026738625316255661473201506763746503048221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2863658750362909781979405095277191844001043713263629821177009366232207784929711913350371016207835639415621792640168456433698244829377 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58927995084064567415273104749213194554974795419664111338784808019599743163271494620522934908351469233851388515442485329609202195858852890737743116371477057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) + ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat))) = N3.frac (58927995084064567415273104749213194554974795419664111338784808019599743163271494620522934908351469233851388515442485329609202195858852890737743116371477057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30904657795 : Int) * 549755813888 - (15452328897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082P08AtanUp - q11EdgeS000G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((58927995084064567415273104749213194554974795419664111338784808019599743163271494620522934908351469233851388515442485329609202195858852890737743116371477057 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) + ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P08AtanUp - q11EdgeS000G018082P08AtanDown)) = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P08AtanSeries.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa64fb3bee181a1e
  have hBridge52 : q11EdgeS000G018082P08AtanSeries.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_310279f3c490ceba
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) - ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat))) = q11EdgeS000G018082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanH0) + ((q11EdgeS000G018082P08AtanDown * q11EdgeS000G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P08AtanUp - q11EdgeS000G018082P08AtanDown)) = q11EdgeS000G018082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a0ff05151034b8e : q11EdgeS000G018082P08AtanShifted.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee3ec3d61acf5ddf : q11EdgeS000G018082P08AtanShifted.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanShifted_exact : atanS q11EdgeS000G018082P08AtanReduced = q11EdgeS000G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P08AtanReduced q11EdgeS000G018082P08AtanRatio q11EdgeS000G018082P08AtanIndex q11EdgeS000G018082P08AtanSeries q11EdgeS000G018082P08AtanShifted
    q11EdgeS000G018082P08AtanIndex_exact q11EdgeS000G018082P08AtanRatio_exact q11EdgeS000G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08AtanSeries.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa64fb3bee181a1e
  have hBridge5 : q11EdgeS000G018082P08AtanSeries.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_310279f3c490ceba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P08AtanSeries.lo) = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P08AtanSeries.hi) = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P08AtanShifted.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a0ff05151034b8e
  have hBridge17 : q11EdgeS000G018082P08AtanShifted.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3ec3d61acf5ddf
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P08AtanSeries.lo) = q11EdgeS000G018082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P08AtanSeries.hi) = q11EdgeS000G018082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a4237914608b226b : q11EdgeS000G018082P08AtanPositive.lo = N3.frac (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f80d7f0347de659 : q11EdgeS000G018082P08AtanPositive.hi = N3.frac (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P08AtanPositive_exact : atanP q11EdgeS000G018082P08AtanMagnitude = q11EdgeS000G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P08AtanMagnitude q11EdgeS000G018082P08AtanReduced q11EdgeS000G018082P08AtanShifted q11EdgeS000G018082P08AtanPositive
    q11EdgeS000G018082P08AtanReduced_exact q11EdgeS000G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08AtanMagnitude = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (9248944402086505679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8988978564086505678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P08AtanShifted.lo = N3.frac (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a0ff05151034b8e
  have hBridge24 : q11EdgeS000G018082P08AtanShifted.hi = N3.frac (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3ec3d61acf5ddf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (58927995085971836884795997952101975577327675956806656956953531238599997140679329771010352746327803712102459965107394239553372135750419921777152035799941697 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P08AtanShifted.hi) = N3.frac (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (58927995084064567413068087511433754022850653496300673618904004360386748200965197408524134913955591060571602832962451887259173415525923179283795467852856767 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P08AtanShifted.lo) = N3.frac (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P08AtanPositive.lo = N3.frac (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4237914608b226b
  have hBridge46 : q11EdgeS000G018082P08AtanPositive.hi = N3.frac (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f80d7f0347de659
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P08AtanShifted.hi) = q11EdgeS000G018082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P08AtanShifted.lo) = q11EdgeS000G018082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P08AtanValue_exact : atanI q11EdgeS000G018082P08AtanArgument = q11EdgeS000G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P08AtanArgument q11EdgeS000G018082P08AtanMagnitude q11EdgeS000G018082P08AtanPositive q11EdgeS000G018082P08AtanValue
    q11EdgeS000G018082P08AtanMagnitude_exact q11EdgeS000G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08AtanArgument = N3.frac (9248944402086505679) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (9248944402086505679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9248944402086505679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P08AtanPositive.lo = N3.frac (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4237914608b226b
  have hBridge10 : q11EdgeS000G018082P08AtanPositive.hi = N3.frac (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f80d7f0347de659
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696212303150 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27358131921093635856306229293122817803563214659313623300153653425912339521044330631220721637227540277601595003276033707872769259122747951300789708109491749133473697234944 rfl
  have hInt13 : (61705282967155646299578848652519209638539896897679659698240024984134144217364637899186711710482503205392676878168922875063394009413620213031977462366798513689381699577219 : Int) * 1099511627776 < ((1696212303150 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12640207904395109405939899692771063438732423623024119061574552866375623494105562306256736400104369650475035499796325069962026563660836990671645058943308250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P08AtanPositive.lo) = N3.frac (1696212303150) 1099511627776 := root129_rdn_cert (1696212303150 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696212303152 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27358132187229397608046212391675149028393203606122846389602520411541551153052723940287487327317861723112978245221264721692326206118531660768929026854663023354471207927807 rfl
  have hInt17 : (61705282967192024577971892842656713132659603465394048525419549876561558044753153586609879008017744641125193126717111629116126838446935817469807076703095835410047096068733 : Int) * 1099511627776 ≤ (1696212303152 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12640207638259347654199916594218732213902434676214895972125685880746411862097168997189970710014048204963652257851094056142469616665053281203505740198136976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G018082P08AtanPositive.hi) = N3.frac (1696212303152) 1099511627776 := root129_rup_cert (1696212303152 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P08AtanValue.lo = N3.frac (848106151575) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G018082P08AtanValue.hi = N3.frac (106013268947) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696212303150 : Int) * 549755813888 = (848106151575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P08AtanPositive.lo) = q11EdgeS000G018082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696212303152 : Int) * 68719476736 = (106013268947 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P08AtanPositive.hi) = q11EdgeS000G018082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P08 : EV := ⟨⟨((-1031186692155 : Rat) / 1099511627776), ((-1031186690169 : Rat) / 1099511627776)⟩, ⟨((319433204537 : Rat) / 2199023255552), ((319433207971 : Rat) / 2199023255552)⟩, ⟨((848106151575 : Rat) / 549755813888), ((106013268947 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G018082P08AtU_exact : edge q11EdgeS000G018082P08U q11EdgeS000G018082Y = q11EdgeS000G018082P08 := by
  refine q11Edge082_exact q11EdgeS000G018082P08U q11EdgeS000G018082Y q11EdgeS000G018082P08LogArgument q11EdgeS000G018082P08AtanArgument q11EdgeS000G018082P08LogValue q11EdgeS000G018082P08AtanValue q11EdgeS000G018082P08
    q11EdgeS000G018082P08LogArgument_exact q11EdgeS000G018082P08AtanArgument_exact q11EdgeS000G018082P08LogValue_exact q11EdgeS000G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P08U = N3.frac (9248944402086505679) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (9248944402086505679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9248944402086505679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P08LogValue.lo = N3.frac (319433204537) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082P08LogValue.hi = N3.frac (319433207971) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319433204537 : Int) * (2199023255552 : Int) = (319433204537 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) = N3.frac (319433204537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319433207971 : Int) * (2199023255552 : Int) = (319433207971 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) = N3.frac (319433207971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P08AtanValue.lo = N3.frac (848106151575) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G018082P08AtanValue.hi = N3.frac (106013268947) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319433204537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879590051015 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879590051015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3519145695137584885050376192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9248944402086505679 : Int) * (-1879590051015 : Int) * (3519145695137584885050376192000 : Int) = (-3476844776110534776326939442837 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (-3476844776110534776326939442837) (3519145695137584885050376192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (848106151575 : Int) * (6873331435815595478614016 : Int) = (344497853761171710703125 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.lo) = N3.frac (344497853761171710703125) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3519145695137584885050376192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3519145695137584885050376192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3476844776110534776326939442837 : Int) * 6873331435815595478614016 + (344497853761171710703125 : Int) * 3519145695137584885050376192000) * (3519145695137584885050376192000 : Int) = (-3300461874984814860446939442837 : Int) * 3519145695137584885050376192000 * 6873331435815595478614016 := rfl
  have hBridge57 : ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.lo)) = N3.frac (-3300461874984814860446939442837) (3519145695137584885050376192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319433207971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879590047581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879590047581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (97213969478938808979292160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9248944402086505679 : Int) * (-1879590047581 : Int) * (97213969478938808979292160000 : Int) = (-96045435628683971297622302279 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (-96045435628683971297622302279) (97213969478938808979292160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (859166429476949434826752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (106013268947 : Int) * (859166429476949434826752 : Int) = (43062231720197238415625 : Int) * 1600322182247321 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.hi) = N3.frac (43062231720197238415625) (859166429476949434826752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (97213969478938808979292160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859166429476949434826752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-96045435628683971297622302279 : Int) * 859166429476949434826752 + (43062231720197238415625 : Int) * 97213969478938808979292160000) * (17595728475687924425251880960000 : Int) = (-16502309343162159362117636712499 : Int) * 97213969478938808979292160000 * 859166429476949434826752 := rfl
  have hBridge77 : ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.hi)) = N3.frac (-16502309343162159362117636712499) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3519145695137584885050376192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1031186692155 : Int) * 3519145695137584885050376192000 ≤ (-3300461874984814860446939442837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3251422738614670295836800319488 rfl
  have hInt80 : (-3300461874984814860446939442837 : Int) * 1099511627776 < ((-1031186692155 : Int)+1) * 3519145695137584885050376192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267722956522914589213575872511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.lo))) = N3.frac (-1031186692155) 1099511627776 := root129_rdn_cert (-1031186692155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1031186690169 : Int)-1) * 17595728475687924425251880960000 < (-16502309343162159362117636712499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11330886543506123551249348427775 rfl
  have hInt84 : (-16502309343162159362117636712499 : Int) * 1099511627776 ≤ (-1031186690169 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6264841932181800874002532532224 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.hi))) = N3.frac (-1031186690169) 1099511627776 := root129_rup_cert (-1031186690169 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P08.g.lo = N3.frac (-1031186692155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1031186692155 : Int) * 1099511627776 = (-1031186692155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.lo))) = q11EdgeS000G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P08.g.hi = N3.frac (-1031186690169) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1031186690169 : Int) * 1099511627776 = (-1031186690169 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P08AtanValue.hi))) = q11EdgeS000G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P08.l.lo = N3.frac (319433204537) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319433204537 : Int) * 2199023255552 = (319433204537 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.lo) = q11EdgeS000G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P08.l.hi = N3.frac (319433207971) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319433207971 : Int) * 2199023255552 = (319433207971 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P08LogValue.hi) = q11EdgeS000G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P08.a.lo = N3.frac (848106151575) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848106151575 : Int) * 549755813888 = (848106151575 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G018082P08AtanValue.lo = q11EdgeS000G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P08.a.hi = N3.frac (106013268947) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106013268947 : Int) * 68719476736 = (106013268947 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G018082P08AtanValue.hi = q11EdgeS000G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P08_exact : edge (q11EdgeS000G018082X - pinnedEdge 8) q11EdgeS000G018082Y = q11EdgeS000G018082P08 := by
  rw [q11EdgeS000G018082P08U_exact]
  exact q11EdgeS000G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
