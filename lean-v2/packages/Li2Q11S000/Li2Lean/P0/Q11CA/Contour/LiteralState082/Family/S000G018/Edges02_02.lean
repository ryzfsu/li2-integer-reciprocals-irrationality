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
def q11EdgeS000G018082P02U : Rat := ((15250152585513959429 : Rat) / 8001610911236605000)
def q11EdgeS000G018082P02LogArgument : Rat := ((232634736118385143898763102224658006041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082P02AtanArgument : Rat := ((15250152585513959429 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082P02U_exact : q11EdgeS000G018082X - pinnedEdge 2 = q11EdgeS000G018082P02U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (16 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (15250152585513959429 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 2) = N3.frac (15250152585513959429) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P02U = N3.frac (15250152585513959429) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15250152585513959429 : Int) * 8001610911236605000 = (15250152585513959429 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 2) = q11EdgeS000G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P02LogArgument_exact : q11EdgeS000G018082P02U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P02LogArgument := by
  have hBridge1 : q11EdgeS000G018082P02U = N3.frac (15250152585513959429) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15250152585513959429 : Int) * (15250152585513959429 : Int) * (64025777174820692220250291926025000000 : Int) = (232567153881458101654763102224658006041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082P02U * q11EdgeS000G018082P02U) = N3.frac (232567153881458101654763102224658006041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02U ^ 2) = (q11EdgeS000G018082P02U * q11EdgeS000G018082P02U) := pow_two q11EdgeS000G018082P02U
  have hBridge8 : (q11EdgeS000G018082P02U ^ 2) = N3.frac (232567153881458101654763102224658006041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((232567153881458101654763102224658006041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P02U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P02LogArgument = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 = (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P02U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P02AtanArgument_exact : q11EdgeS000G018082P02U / q11EdgeS000G018082Y = q11EdgeS000G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P02U = N3.frac (15250152585513959429) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15250152585513959429 : Int) * 1600322182247321 * (259965838000000000 : Int) = (15250152585513959429 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P02U / q11EdgeS000G018082Y) = N3.frac (15250152585513959429) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P02AtanArgument = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15250152585513959429 : Int) * 259965838000000000 = (15250152585513959429 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P02U / q11EdgeS000G018082Y) = q11EdgeS000G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P02LogK : Int := 2
def q11EdgeS000G018082P02LogDown : Rat := ((499378158051 : Rat) / 549755813888)
def q11EdgeS000G018082P02LogUp : Rat := ((998756316103 : Rat) / 1099511627776)
def q11EdgeS000G018082P02LogY : Rat := ((-50377655837 : Rat) / 1049133971939)
theorem q11EdgeS000G018082P02LogK_exact : logRed q11EdgeS000G018082P02LogArgument = q11EdgeS000G018082P02LogK := by
  have hBridge1 : q11EdgeS000G018082P02LogArgument = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5968395241874005264934865666961771561 : Int) * 232634736118385143898763102224658006041 + (-21685891423893881670289796105650763968 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P02LogArgument.num = (232634736118385143898763102224658006041 : Int) ∧ q11EdgeS000G018082P02LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (5968395241874005264934865666961771561) (-21685891423893881670289796105650763968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 232634736118385143898763102224658006041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232634736118385143898763102224658006041 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232634736118385143898763102224658006041 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232634736118385143898763102224658006041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P02LogArgument / pow2z (2 : Int)) = N3.frac (232634736118385143898763102224658006041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (256103108699282768881001167704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256103108699282768881001167704099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232634736118385143898763102224658006041 : Int) * 3 ≤ (4 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326508226441975643827715364142425981877 rfl
  have hBridge42 : (q11EdgeS000G018082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256103108699282768881001167704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256103108699282768881001167704099999999 rfl
  have hInt45 : (2 : Int) * 256103108699282768881001167704100000000 ≤ (232634736118385143898763102224658006041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185697990956589893934286971265774018123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232634736118385143898763102224658006041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G018082P02LogDown_exact : rdn (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK) = q11EdgeS000G018082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogArgument = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232634736118385143898763102224658006041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK) = N3.frac (232634736118385143898763102224658006041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998756316102 : Int) * 256103108699282768881001167704100000000 ≤ (232634736118385143898763102224658006041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142231430002406333997865632151394816 rfl
  have hInt18 : (232634736118385143898763102224658006041 : Int) * 1099511627776 < ((998756316102 : Int)+1) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255960877269280362547003302071948605183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK)) = N3.frac (998756316102) 1099511627776 := root129_rdn_cert (998756316102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P02LogDown = N3.frac (499378158051) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998756316102 : Int) * 549755813888 = (499378158051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK)) = q11EdgeS000G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P02LogUp_exact : rup (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK) = q11EdgeS000G018082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogArgument = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232634736118385143898763102224658006041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (232634736118385143898763102224658006041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK) = N3.frac (232634736118385143898763102224658006041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998756316103 : Int)-1) * 256103108699282768881001167704100000000 < (232634736118385143898763102224658006041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142231430002406333997865632151394815 rfl
  have hInt18 : (232634736118385143898763102224658006041 : Int) * 1099511627776 ≤ (998756316103 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255960877269280362547003302071948605184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK)) = N3.frac (998756316103) 1099511627776 := root129_rup_cert (998756316103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P02LogUp = N3.frac (998756316103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998756316103 : Int) * 1099511627776 = (998756316103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P02LogArgument / pow2z q11EdgeS000G018082P02LogK)) = q11EdgeS000G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P02LogY_exact : logCoordinate q11EdgeS000G018082P02LogDown = q11EdgeS000G018082P02LogY := by
  have hBridge1 : q11EdgeS000G018082P02LogDown = N3.frac (499378158051) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499378158051 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50377655837 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P02LogDown - (1 : Rat)) = N3.frac (-50377655837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499378158051 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049133971939 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P02LogDown + (1 : Rat)) = N3.frac (1049133971939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50377655837 : Int) * 549755813888 * (1049133971939 : Int) = (-50377655837 : Int) * 549755813888 * (1049133971939 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P02LogDown - (1 : Rat)) / (q11EdgeS000G018082P02LogDown + (1 : Rat))) = N3.frac (-50377655837) (1049133971939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P02LogDown = ((q11EdgeS000G018082P02LogDown - (1 : Rat)) / (q11EdgeS000G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P02LogDown = N3.frac (-50377655837) (1049133971939) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt23 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50377655837 : Int) * 1049133971939 = (-50377655837 : Int) * 1049133971939 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P02LogDown = q11EdgeS000G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P02LogH0 : Rat := ((5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788 : Rat) / 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465)
def q11EdgeS000G018082P02LogH1 : Rat := ((1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867 : Rat) / 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665)
def q11EdgeS000G018082P02LogH2 : Rat := ((925624626138578874990839742011342384354404102133026882555387505753863678048 : Rat) / 4620499628436244655189442301349674874764203648203363976082477814707375280865)
def q11EdgeS000G018082P02LogH3 : Rat := ((120154105396352144617736895243621016429547940569375 : Rat) / 839570238472263613609175548869780326531616176463813)
def q11EdgeS000G018082P02LogH4 : Rat := ((12130344175710207815152052 : Rat) / 108967527016573741502552379)
def q11EdgeS000G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P02LogP1 : Rat := ((2537908207631220170569 : Rat) / 1100682091076502439419721)
def q11EdgeS000G018082P02LogP2 : Rat := ((6440978070361912552020448823299157453783761 : Rat) / 1211501065616542010980051297070390081575203717841)
def q11EdgeS000G018082P02LogP3 : Rat := ((16346611109944196602194046425121834309961859754517900352862330009 : Rat) / 1333477526244226451714124762294278463135412308283799127296530393854942361)
def q11EdgeS000G018082P02LogP4 : Rat := ((41486198502883066521773870820164310494248094667714266164068748800080989098655747305121 : Rat) / 1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281)
def q11EdgeS000G018082P02LogP5 : Rat := ((105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849 : Rat) / 1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601)
def q11EdgeS000G018082P02LogP6 : Rat := ((267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081 : Rat) / 1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321)
theorem q11EdgeS000G018082P02LogH6_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 6 0 = q11EdgeS000G018082P02LogH6 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P02LogH5_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 5 1 = q11EdgeS000G018082P02LogH5 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100682091076502439419721 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH6)) = q11EdgeS000G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 5 0 q11EdgeS000G018082P02LogH6 q11EdgeS000G018082P02LogH5 q11EdgeS000G018082P02LogH6_exact hBridge32
theorem q11EdgeS000G018082P02LogH4_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 4 2 = q11EdgeS000G018082P02LogH4 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH4 = N3.frac (12130344175710207815152052) (108967527016573741502552379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12107503001841526833616931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (1 : Int) * (12107503001841526833616931 : Int) = (2537908207631220170569 : Int) * 1100682091076502439419721 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH5) = N3.frac (2537908207631220170569) (12107503001841526833616931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12107503001841526833616931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108967527016573741502552379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12107503001841526833616931 + (2537908207631220170569 : Int) * 9) * (108967527016573741502552379 : Int) = (12130344175710207815152052 : Int) * 9 * 12107503001841526833616931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH5)) = N3.frac (12130344175710207815152052) (108967527016573741502552379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108967527016573741502552379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108967527016573741502552379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12130344175710207815152052 : Int) * 108967527016573741502552379 = (12130344175710207815152052 : Int) * 108967527016573741502552379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH5)) = q11EdgeS000G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 4 1 q11EdgeS000G018082P02LogH5 q11EdgeS000G018082P02LogH4 q11EdgeS000G018082P02LogH5_exact hBridge32
theorem q11EdgeS000G018082P02LogH3_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 3 3 = q11EdgeS000G018082P02LogH3 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH3 = N3.frac (120154105396352144617736895243621016429547940569375) (839570238472263613609175548869780326531616176463813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH4 = N3.frac (12130344175710207815152052) (108967527016573741502552379) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108967527016573741502552379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119938605496037659087025078409968618075945168066259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (12130344175710207815152052 : Int) * (119938605496037659087025078409968618075945168066259 : Int) = (30785700044926504387402404807485479086110357588 : Int) * 1100682091076502439419721 * 108967527016573741502552379 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH4) = N3.frac (30785700044926504387402404807485479086110357588) (119938605496037659087025078409968618075945168066259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119938605496037659087025078409968618075945168066259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (839570238472263613609175548869780326531616176463813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119938605496037659087025078409968618075945168066259 + (30785700044926504387402404807485479086110357588 : Int) * 7) * (839570238472263613609175548869780326531616176463813 : Int) = (120154105396352144617736895243621016429547940569375 : Int) * 7 * 119938605496037659087025078409968618075945168066259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH4)) = N3.frac (120154105396352144617736895243621016429547940569375) (839570238472263613609175548869780326531616176463813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (839570238472263613609175548869780326531616176463813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (839570238472263613609175548869780326531616176463813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120154105396352144617736895243621016429547940569375 : Int) * 839570238472263613609175548869780326531616176463813 = (120154105396352144617736895243621016429547940569375 : Int) * 839570238472263613609175548869780326531616176463813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH4)) = q11EdgeS000G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 3 2 q11EdgeS000G018082P02LogH4 q11EdgeS000G018082P02LogH3 q11EdgeS000G018082P02LogH4_exact hBridge32
theorem q11EdgeS000G018082P02LogH2_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 2 4 = q11EdgeS000G018082P02LogH2 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH2 = N3.frac (925624626138578874990839742011342384354404102133026882555387505753863678048) (4620499628436244655189442301349674874764203648203363976082477814707375280865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH3 = N3.frac (120154105396352144617736895243621016429547940569375) (839570238472263613609175548869780326531616176463813) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (839570238472263613609175548869780326531616176463813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (924099925687248931037888460269934974952840729640672795216495562941475056173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (120154105396352144617736895243621016429547940569375 : Int) * (924099925687248931037888460269934974952840729640672795216495562941475056173 : Int) = (304940090265988790590256348281481880312674498470817467778388562477724375 : Int) * 1100682091076502439419721 * 839570238472263613609175548869780326531616176463813 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH3) = N3.frac (304940090265988790590256348281481880312674498470817467778388562477724375) (924099925687248931037888460269934974952840729640672795216495562941475056173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (924099925687248931037888460269934974952840729640672795216495562941475056173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4620499628436244655189442301349674874764203648203363976082477814707375280865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 924099925687248931037888460269934974952840729640672795216495562941475056173 + (304940090265988790590256348281481880312674498470817467778388562477724375 : Int) * 5) * (4620499628436244655189442301349674874764203648203363976082477814707375280865 : Int) = (925624626138578874990839742011342384354404102133026882555387505753863678048 : Int) * 5 * 924099925687248931037888460269934974952840729640672795216495562941475056173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH3)) = N3.frac (925624626138578874990839742011342384354404102133026882555387505753863678048) (4620499628436244655189442301349674874764203648203363976082477814707375280865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4620499628436244655189442301349674874764203648203363976082477814707375280865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4620499628436244655189442301349674874764203648203363976082477814707375280865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (925624626138578874990839742011342384354404102133026882555387505753863678048 : Int) * 4620499628436244655189442301349674874764203648203363976082477814707375280865 = (925624626138578874990839742011342384354404102133026882555387505753863678048 : Int) * 4620499628436244655189442301349674874764203648203363976082477814707375280865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH3)) = q11EdgeS000G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 2 3 q11EdgeS000G018082P02LogH3 q11EdgeS000G018082P02LogH2 q11EdgeS000G018082P02LogH3_exact hBridge32
theorem q11EdgeS000G018082P02LogH1_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 1 5 = q11EdgeS000G018082P02LogH1 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH1 = N3.frac (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867) (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH2 = N3.frac (925624626138578874990839742011342384354404102133026882555387505753863678048) (4620499628436244655189442301349674874764203648203363976082477814707375280865) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4620499628436244655189442301349674874764203648203363976082477814707375280865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (925624626138578874990839742011342384354404102133026882555387505753863678048 : Int) * (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) = (2349150335862678980550139844375326514604934062382721245283705608452864382449070239724232260969312 : Int) * 1100682091076502439419721 * 4620499628436244655189442301349674874764203648203363976082477814707375280865 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH2) = N3.frac (2349150335862678980550139844375326514604934062382721245283705608452864382449070239724232260969312) (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 + (2349150335862678980550139844375326514604934062382721245283705608452864382449070239724232260969312 : Int) * 3) * (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) = (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867 : Int) * 3 * 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH2)) = N3.frac (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867) (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867 : Int) * 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 = (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867 : Int) * 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH2)) = q11EdgeS000G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 1 4 q11EdgeS000G018082P02LogH2 q11EdgeS000G018082P02LogH1 q11EdgeS000G018082P02LogH2_exact hBridge32
theorem q11EdgeS000G018082P02LogH0_exact : hsum (q11EdgeS000G018082P02LogY ^ 2) 0 6 = q11EdgeS000G018082P02LogH0 := by
  have hBridge1 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt2 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge6 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge8 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P02LogH0 = N3.frac (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788) (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P02LogH1 = N3.frac (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867) (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665) := rfl
  have hInt19 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2537908207631220170569 : Int) * (1697582881284332119038808989858711209631077545860907745085182805993731439935121883525149828925948867 : Int) * (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) = (4308309527545761741301604884834725172274835426847657730783137464228622074199182570804401455348361250837570082897912295323 : Int) * 1100682091076502439419721 * 5085701192845408320174776550043007649349417835395575071519697301155835726658018439856276789994938665 := rfl
  have hBridge23 : ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH1) = N3.frac (4308309527545761741301604884834725172274835426847657730783137464228622074199182570804401455348361250837570082897912295323) (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 + (4308309527545761741301604884834725172274835426847657730783137464228622074199182570804401455348361250837570082897912295323 : Int) * 1) * (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) = (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788 : Int) * 1 * 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH1)) = N3.frac (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788) (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788 : Int) * 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 = (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788 : Int) * 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P02LogY ^ 2) * q11EdgeS000G018082P02LogH1)) = q11EdgeS000G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 0 5 q11EdgeS000G018082P02LogH1 q11EdgeS000G018082P02LogH0 q11EdgeS000G018082P02LogH1_exact hBridge32
theorem q11EdgeS000G018082P02LogP0_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P02LogP0 := by
  have hBridge1 : q11EdgeS000G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P02LogP1_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P02LogP1 := by
  have hBridge1 : q11EdgeS000G018082P02LogP1 = N3.frac (2537908207631220170569) (1100682091076502439419721) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2537908207631220170569 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP0 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2537908207631220170569 : Int) * 1100682091076502439419721 = (2537908207631220170569 : Int) * 1100682091076502439419721 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP0 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 0 q11EdgeS000G018082P02LogP0 q11EdgeS000G018082P02LogP1 q11EdgeS000G018082P02LogP0_exact hBridge19
theorem q11EdgeS000G018082P02LogP2_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P02LogP2 := by
  have hBridge1 : q11EdgeS000G018082P02LogP2 = N3.frac (6440978070361912552020448823299157453783761) (1211501065616542010980051297070390081575203717841) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP1 = N3.frac (2537908207631220170569) (1100682091076502439419721) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211501065616542010980051297070390081575203717841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2537908207631220170569 : Int) * (2537908207631220170569 : Int) * (1211501065616542010980051297070390081575203717841 : Int) = (6440978070361912552020448823299157453783761 : Int) * 1100682091076502439419721 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP1 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (6440978070361912552020448823299157453783761) (1211501065616542010980051297070390081575203717841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211501065616542010980051297070390081575203717841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211501065616542010980051297070390081575203717841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6440978070361912552020448823299157453783761 : Int) * 1211501065616542010980051297070390081575203717841 = (6440978070361912552020448823299157453783761 : Int) * 1211501065616542010980051297070390081575203717841 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP1 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 1 q11EdgeS000G018082P02LogP1 q11EdgeS000G018082P02LogP2 q11EdgeS000G018082P02LogP1_exact hBridge19
theorem q11EdgeS000G018082P02LogP3_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P02LogP3 := by
  have hBridge1 : q11EdgeS000G018082P02LogP3 = N3.frac (16346611109944196602194046425121834309961859754517900352862330009) (1333477526244226451714124762294278463135412308283799127296530393854942361) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP2 = N3.frac (6440978070361912552020448823299157453783761) (1211501065616542010980051297070390081575203717841) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1211501065616542010980051297070390081575203717841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1333477526244226451714124762294278463135412308283799127296530393854942361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6440978070361912552020448823299157453783761 : Int) * (2537908207631220170569 : Int) * (1333477526244226451714124762294278463135412308283799127296530393854942361 : Int) = (16346611109944196602194046425121834309961859754517900352862330009 : Int) * 1211501065616542010980051297070390081575203717841 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP2 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (16346611109944196602194046425121834309961859754517900352862330009) (1333477526244226451714124762294278463135412308283799127296530393854942361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1333477526244226451714124762294278463135412308283799127296530393854942361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1333477526244226451714124762294278463135412308283799127296530393854942361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16346611109944196602194046425121834309961859754517900352862330009 : Int) * 1333477526244226451714124762294278463135412308283799127296530393854942361 = (16346611109944196602194046425121834309961859754517900352862330009 : Int) * 1333477526244226451714124762294278463135412308283799127296530393854942361 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP2 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 2 q11EdgeS000G018082P02LogP2 q11EdgeS000G018082P02LogP3 q11EdgeS000G018082P02LogP2_exact hBridge19
theorem q11EdgeS000G018082P02LogP4_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P02LogP4 := by
  have hBridge1 : q11EdgeS000G018082P02LogP4 = N3.frac (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121) (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP3 = N3.frac (16346611109944196602194046425121834309961859754517900352862330009) (1333477526244226451714124762294278463135412308283799127296530393854942361) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1333477526244226451714124762294278463135412308283799127296530393854942361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16346611109944196602194046425121834309961859754517900352862330009 : Int) * (2537908207631220170569 : Int) * (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 : Int) = (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121 : Int) * 1333477526244226451714124762294278463135412308283799127296530393854942361 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP3 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121) (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121 : Int) * 1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 = (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121 : Int) * 1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP3 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 3 q11EdgeS000G018082P02LogP3 q11EdgeS000G018082P02LogP4 q11EdgeS000G018082P02LogP3_exact hBridge19
theorem q11EdgeS000G018082P02LogP5_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P02LogP5 := by
  have hBridge1 : q11EdgeS000G018082P02LogP5 = N3.frac (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849) (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP4 = N3.frac (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121) (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41486198502883066521773870820164310494248094667714266164068748800080989098655747305121 : Int) * (2537908207631220170569 : Int) * (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 : Int) = (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849 : Int) * 1467734831990016831219271731614143621745863733158896124536709177822752013465517587260108741701281 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP4 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849) (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849 : Int) * 1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 = (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849 : Int) * 1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP4 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 4 q11EdgeS000G018082P02LogP4 q11EdgeS000G018082P02LogP5 q11EdgeS000G018082P02LogP4_exact hBridge19
theorem q11EdgeS000G018082P02LogP6_exact : (q11EdgeS000G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P02LogP6 := by
  have hBridge1 : q11EdgeS000G018082P02LogP6 = N3.frac (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081) (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321) := rfl
  have hBridge2 : q11EdgeS000G018082P02LogP5 = N3.frac (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849) (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601) := rfl
  have hBridge3 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hInt4 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge8 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge10 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge9.trans hBridge8
  have hInt11 : (1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105288163683884972982186092640788700983399953746090533038330344557385085454785489773252429410597639707183849 : Int) * (2537908207631220170569 : Int) * (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 : Int) = (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081 : Int) * 1615509444020590711980152731707253892445969708839071810417957864124728550979483405889947686369699021846340107099962362601 * 1100682091076502439419721 := rfl
  have hBridge15 : (q11EdgeS000G018082P02LogP5 * (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081) (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081 : Int) * 1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 = (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081 : Int) * 1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 := rfl
  have hBridge19 : (q11EdgeS000G018082P02LogP5 * (q11EdgeS000G018082P02LogY ^ 2)) = q11EdgeS000G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02LogY ^ 2) 5 q11EdgeS000G018082P02LogP5 q11EdgeS000G018082P02LogP6 q11EdgeS000G018082P02LogP5_exact hBridge19
def q11EdgeS000G018082P02LogPositive : QI := ⟨((1418572086479 : Rat) / 1099511627776), ((1418572086481 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P02LogPositive_exact : logPos q11EdgeS000G018082P02LogArgument q11EdgeS000G018082P02LogK = q11EdgeS000G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P02LogArgument q11EdgeS000G018082P02LogK q11EdgeS000G018082P02LogDown q11EdgeS000G018082P02LogUp q11EdgeS000G018082P02LogY q11EdgeS000G018082P02LogH0 q11EdgeS000G018082P02LogP6 q11EdgeS000G018082P02LogPositive
    q11EdgeS000G018082P02LogDown_exact q11EdgeS000G018082P02LogUp_exact q11EdgeS000G018082P02LogY_exact q11EdgeS000G018082P02LogH0_exact q11EdgeS000G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02LogDown = N3.frac (499378158051) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P02LogUp = N3.frac (998756316103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P02LogY = N3.frac (-50377655837) (1049133971939) := rfl
  have hBridge7 : q11EdgeS000G018082P02LogH0 = N3.frac (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788) (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465) := rfl
  have hBridge8 : q11EdgeS000G018082P02LogP6 = N3.frac (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081) (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499378158051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499378158050 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049133971939 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049133971938 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50377655837 : Int) * 1 < (0 : Int) * 1049133971939 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50377655836 rfl
  have hBridge16 : q11EdgeS000G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P02LogY) = N3.frac (50377655837) (1049133971939) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50377655837) (1049133971939))
  have hInt18 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50377655837 : Int) * (5602048533058892578752530820250469462497559876554231480829007136656413051218109183979473134726355471948406041184267498707788 : Int) * (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) = (-282218072980611607184748416455313460719380449913349279007234584976893603613180958092406811653831869139138507363512675948845786095558556 : Int) * 1049133971939 * 5597740223531346817011229215365634737325285041127383823098223999192184429143910001408668733271007110697568471101369586412465 := rfl
  have hBridge22 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0) = N3.frac (-282218072980611607184748416455313460719380449913349279007234584976893603613180958092406811653831869139138507363512675948845786095558556) (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-282218072980611607184748416455313460719380449913349279007234584976893603613180958092406811653831869139138507363512675948845786095558556 : Int) * (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) = (-564436145961223214369496832910626921438760899826698558014469169953787207226361916184813623307663738278277014727025351897691572191117112 : Int) * 1 * 5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) = N3.frac (-564436145961223214369496832910626921438760899826698558014469169953787207226361916184813623307663738278277014727025351897691572191117112) (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1865530490188273429361667432031719759355792947505229798890357752519979275880758178334093999698713708911764410777705836556801160668165865470195065720325498419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50377655837 : Int) * (267211694779751039214902013356711409173857992857053214804137203810696400741577576369438247475822526214142041507146139380421940081 : Int) * (1865530490188273429361667432031719759355792947505229798890357752519979275880758178334093999698713708911764410777705836556801160668165865470195065720325498419 : Int) = (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 1049133971939 * 1778162312998421645290665654275896771996458285116911412227617149991463551644705920345910846970280236599708073517886263854004932330282186632254321 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) = N3.frac (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797) (1865530490188273429361667432031719759355792947505229798890357752519979275880758178334093999698713708911764410777705836556801160668165865470195065720325498419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049133971939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50377655837 : Int) * (-50377655837 : Int) * (1100682091076502439419721 : Int) = (2537908207631220170569 : Int) * 1049133971939 * 1049133971939 := rfl
  have hBridge37 : (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) = N3.frac (2537908207631220170569) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P02LogY ^ 2) = (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogY) := pow_two q11EdgeS000G018082P02LogY
  have hBridge39 : (q11EdgeS000G018082P02LogY ^ 2) = N3.frac (2537908207631220170569) (1100682091076502439419721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100682091076502439419721 - (2537908207631220170569 : Int) * 1) * (1100682091076502439419721 : Int) = (1098144182868871219249152 : Int) * 1 * 1100682091076502439419721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2)) = N3.frac (1098144182868871219249152) (1100682091076502439419721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1865530490188273429361667432031719759355792947505229798890357752519979275880758178334093999698713708911764410777705836556801160668165865470195065720325498419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100682091076502439419721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1861229025504674757050406717702058454456289092338669496624080554691337259925833336994039758703564526981959693197629716317074659407233399444115345575434518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098144182868871219249152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 1100682091076502439419721 * (1861229025504674757050406717702058454456289092338669496624080554691337259925833336994039758703564526981959693197629716317074659407233399444115345575434518528 : Int) = (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 1865530490188273429361667432031719759355792947505229798890357752519979275880758178334093999698713708911764410777705836556801160668165865470195065720325498419 * (1098144182868871219249152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))) = N3.frac (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797) (1861229025504674757050406717702058454456289092338669496624080554691337259925833336994039758703564526981959693197629716317074659407233399444115345575434518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1861229025504674757050406717702058454456289092338669496624080554691337259925833336994039758703564526981959693197629716317074659407233399444115345575434518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * (930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 : Int) = (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 1 * 1861229025504674757050406717702058454456289092338669496624080554691337259925833336994039758703564526981959693197629716317074659407233399444115345575434518528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2)))) = N3.frac (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797) (930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G018082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G018082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998756316103 : Int) * 549755813888 - (499378158051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998756316102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499378158051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998756316102 : Int) = (1 : Int) * 1099511627776 * (499378158051 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) / q11EdgeS000G018082P02LogDown) = N3.frac (1) (998756316102) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-564436145961223214369496832910626921438760899826698558014469169953787207226361916184813623307663738278277014727025351897691572191117112 : Int) * 930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 - (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635) * (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) = (-103305378381373747680168121991848545092833571638655374970422245116239741197789647372457908860367842938958963947625783257694104276682636683695304908971047512039 : Int) * 5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 * 930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) = N3.frac (-103305378381373747680168121991848545092833571638655374970422245116239741197789647372457908860367842938958963947625783257694104276682636683695304908971047512039) (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-103305378381373747680168121991848545092833571638655374970422245116239741197789647372457908860367842938958963947625783257694104276682636683695304908971047512039 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) * (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Int) = (132252373599175031270235587370669279959036554674838758891031730972768773979790484075132802479107188454086590696934980414106131340129859309817236324523955722598163525414257353 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogK : Rat) * L2.lo)) = N3.frac (132252373599175031270235587370669279959036554674838758891031730972768773979790484075132802479107188454086590696934980414106131340129859309817236324523955722598163525414257353) (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-564436145961223214369496832910626921438760899826698558014469169953787207226361916184813623307663738278277014727025351897691572191117112 : Int) * 930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 + (13461498795235787370111424310562784485491902461664231193397257417302788175853826718776143996361421204107958329279576985770128913244453902797 : Int) * 5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635) * (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) = (-103305378381373716584105904997179720135443414238623213484127558671865684450125013403017222638028122566066332352742801768310363640859799554697515314282532050969 : Int) * 5872779434596147599005135919481306822133949232253313160786814677209229577553579609210623713282891449756852267075995412095723090989819635 * 930614512752337378525203358851029227228144546169334748312040277345668629962916668497019879351782263490979846598814858158537329703616699722057672787717259264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) = N3.frac (-103305378381373716584105904997179720135443414238623213484127558671865684450125013403017222638028122566066332352742801768310363640859799554697515314282532050969) (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998756316102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-103305378381373716584105904997179720135443414238623213484127558671865684450125013403017222638028122566066332352742801768310363640859799554697515314282532050969 : Int) * 998756316102 + (1 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) * (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) = (-103305378380297518371488867134552904949941244549688514779749861032901385413682285399392752446698326759162349437627123575713249706284986818813854189961949354009 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 * 998756316102 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) / q11EdgeS000G018082P02LogDown)) = N3.frac (-103305378380297518371488867134552904949941244549688514779749861032901385413682285399392752446698326759162349437627123575713249706284986818813854189961949354009) (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-103305378380297518371488867134552904949941244549688514779749861032901385413682285399392752446698326759162349437627123575713249706284986818813854189961949354009 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920) * (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Int) = (132252373599277668495465706540071740008406895675196647847632816443444196557906726962032145106526074036440633744964048093572857454025362562535939780508495969026458014715903287 : Int) * 1074859762228949672196609879472938757448506950825581634300406520334247267607168752114057960651308514332081722821631161173110615807677288178976612069813434449920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) / q11EdgeS000G018082P02LogDown)) + ((q11EdgeS000G018082P02LogK : Rat) * L2.hi)) = N3.frac (132252373599277668495465706540071740008406895675196647847632816443444196557906726962032145106526074036440633744964048093572857454025362562535939780508495969026458014715903287) (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418572086479 : Int) * 102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 ≤ (132252373599175031270235587370669279959036554674838758891031730972768773979790484075132802479107188454086590696934980414106131340129859309817236324523955722598163525414257353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41414242120600188572113173763757593473540189933010485285519326158308696007257142687841584003985521988889188648417602069333505367642537288519134476859517776460846915207036928 rfl
  have hInt115 : (132252373599175031270235587370669279959036554674838758891031730972768773979790484075132802479107188454086590696934980414106131340129859309817236324523955722598163525414257353 : Int) * 1099511627776 < ((1418572086479 : Int)+1) * 102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61092372777027610671490521101749413882007424243318329631130160415315654312335214195594424511497238853632643133125286683900462967287624013949795964979074223539153084792963071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogK : Rat) * L2.lo))) = N3.frac (1418572086479) 1099511627776 := root129_rdn_cert (1418572086479 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418572086481 : Int)-1) * 102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 < (132252373599277668495465706540071740008406895675196647847632816443444196557906726962032145106526074036440633744964048093572857454025362562535939780508495969026458014715903287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51758449806152653460669421040243543277687260992195376519706832605937078007742463542089151546494334819584109681005754434911090796156710315848819076379169772004185283558899711 rfl
  have hInt119 : (132252373599277668495465706540071740008406895675196647847632816443444196557906726962032145106526074036440633744964048093572857454025362562535939780508495969026458014715903287 : Int) * 1099511627776 ≤ (1418572086481 : Int) * 102506614897627799243603694865507007355547614176328814916649486573624350319592356883436008515482760842521831781542888753233968334930161302468930441838592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50748165091475145782934273825263464077860353184133438396942653967687272311849893341346856968988426022937722100537134318322877538773450986620111365459422227995814716441100288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) / q11EdgeS000G018082P02LogDown)) + ((q11EdgeS000G018082P02LogK : Rat) * L2.hi))) = N3.frac (1418572086481) 1099511627776 := root129_rup_cert (1418572086481 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P02LogPositive.lo = N3.frac (1418572086479) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G018082P02LogPositive.hi = N3.frac (1418572086481) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418572086479 : Int) * 1099511627776 = (1418572086479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogK : Rat) * L2.lo))) = q11EdgeS000G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418572086481 : Int) * 1099511627776 = (1418572086481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P02LogY * q11EdgeS000G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P02LogY) * q11EdgeS000G018082P02LogP6) / ((1 : Rat) - (q11EdgeS000G018082P02LogY ^ 2))))) + ((q11EdgeS000G018082P02LogUp - q11EdgeS000G018082P02LogDown) / q11EdgeS000G018082P02LogDown)) + ((q11EdgeS000G018082P02LogK : Rat) * L2.hi))) = q11EdgeS000G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P02LogValue : QI := ⟨((1418572086479 : Rat) / 1099511627776), ((1418572086481 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G018082P02LogValue_exact : logI q11EdgeS000G018082P02LogArgument = q11EdgeS000G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P02LogArgument q11EdgeS000G018082P02LogK q11EdgeS000G018082P02LogPositive q11EdgeS000G018082P02LogValue q11EdgeS000G018082P02LogK_exact q11EdgeS000G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02LogArgument = N3.frac (232634736118385143898763102224658006041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (232634736118385143898763102224658006041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232634736118385143898763102224658006040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P02LogPositive.lo = N3.frac (1418572086479) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G018082P02LogPositive.hi = N3.frac (1418572086481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G018082P02LogValue.lo = N3.frac (1418572086479) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G018082P02LogValue.hi = N3.frac (1418572086481) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418572086479 : Int) * 1099511627776 = (1418572086479 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G018082P02LogPositive.lo = q11EdgeS000G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418572086481 : Int) * 1099511627776 = (1418572086481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G018082P02LogPositive.hi = q11EdgeS000G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P02AtanMagnitude : Rat := ((15250152585513959429 : Rat) / 259965838000000000)
def q11EdgeS000G018082P02AtanReduced : Rat := ((259965838000000000 : Rat) / 15250152585513959429)
def q11EdgeS000G018082P02AtanRatio : Rat := ((259965838000000000 : Rat) / 15250152585513959429)
def q11EdgeS000G018082P02AtanDown : Rat := ((18743121427 : Rat) / 1099511627776)
def q11EdgeS000G018082P02AtanUp : Rat := ((4685780357 : Rat) / 274877906944)
def q11EdgeS000G018082P02AtanIndex : Nat := 0
theorem q11EdgeS000G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P02AtanArgument = q11EdgeS000G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P02AtanArgument = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (15250152585513959429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15250152585513959429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P02AtanMagnitude = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15250152585513959429 : Int) * 259965838000000000 = (15250152585513959429 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P02AtanArgument = q11EdgeS000G018082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P02AtanMagnitude = q11EdgeS000G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P02AtanMagnitude = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (15250152585513959429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14990186747513959428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (15250152585513959429 : Int) = (259965838000000000 : Int) * 1 * (15250152585513959429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P02AtanMagnitude) = N3.frac (259965838000000000) (15250152585513959429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P02AtanReduced = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hInt14 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 15250152585513959429 = (259965838000000000 : Int) * 15250152585513959429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P02AtanMagnitude) = q11EdgeS000G018082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P02AtanIndex_exact : atIdx q11EdgeS000G018082P02AtanReduced = q11EdgeS000G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P02AtanReduced = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15250152585513959429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15250152585513959428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 15250152585513959429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13170425881513959428 rfl
  have hBridge13 : q11EdgeS000G018082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P02AtanIndex]
theorem q11EdgeS000G018082P02AtanRatio_exact : (q11EdgeS000G018082P02AtanReduced - (q11EdgeS000G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P02AtanReduced * ((q11EdgeS000G018082P02AtanIndex : Rat) / 4)) = q11EdgeS000G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P02AtanReduced = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 15250152585513959429) * (15250152585513959429 : Int) = (259965838000000000 : Int) * 15250152585513959429 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P02AtanReduced - ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (15250152585513959429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15250152585513959429 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P02AtanReduced * ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P02AtanReduced * ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (15250152585513959429 : Int) = (259965838000000000 : Int) * 15250152585513959429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P02AtanReduced - ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P02AtanReduced * ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (15250152585513959429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P02AtanRatio = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hInt35 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15250152585513959429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 15250152585513959429 = (259965838000000000 : Int) * 15250152585513959429 := rfl
  have hBridge38 : ((q11EdgeS000G018082P02AtanReduced - ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P02AtanReduced * ((q11EdgeS000G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P02AtanDown_exact : rdn q11EdgeS000G018082P02AtanRatio = q11EdgeS000G018082P02AtanDown := by
  have hBridge1 : q11EdgeS000G018082P02AtanRatio = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hInt2 : 0 < (15250152585513959429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18743121427 : Int) * 15250152585513959429 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14965773506701414817 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((18743121427 : Int)+1) * 15250152585513959429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284379078812544611 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P02AtanRatio) = N3.frac (18743121427) 1099511627776 := root129_rdn_cert (18743121427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18743121427 : Int) * 1099511627776 = (18743121427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P02AtanRatio) = q11EdgeS000G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P02AtanUp_exact : rup q11EdgeS000G018082P02AtanRatio = q11EdgeS000G018082P02AtanUp := by
  have hBridge1 : q11EdgeS000G018082P02AtanRatio = N3.frac (259965838000000000) (15250152585513959429) := rfl
  have hInt2 : 0 < (15250152585513959429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18743121428 : Int)-1) * 15250152585513959429 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14965773506701414816 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (18743121428 : Int) * 15250152585513959429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284379078812544612 rfl
  have hBridge5 : (rup q11EdgeS000G018082P02AtanRatio) = N3.frac (18743121428) 1099511627776 := root129_rup_cert (18743121428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P02AtanUp = N3.frac (4685780357) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18743121428 : Int) * 274877906944 = (4685780357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P02AtanRatio) = q11EdgeS000G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P02AtanH0 : Rat := ((8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G018082P02AtanH1 : Rat := ((2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G018082P02AtanH2 : Rat := ((1224170924356156486322394377792012530895508381619395891969066536029953152413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G018082P02AtanH3 : Rat := ((144655967878307819348994033797556762926764162449199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G018082P02AtanH4 : Rat := ((13295022274353475523120975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P02AtanP1 : Rat := ((351304600827266516329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082P02AtanP2 : Rat := ((123414922562405065909075515839119623636241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082P02AtanP3 : Rat := ((43356230106913719768375551440038125186897342272454699582679289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082P02AtanP4 : Rat := ((15231243111084438999446285918981000776707575222396745632895662249656745519088610081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082P02AtanP5 : Rat := ((5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082P02AtanP6 : Rat := ((1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082P02AtanH6_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 6 0 = q11EdgeS000G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P02AtanH5_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 5 1 = q11EdgeS000G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-351304600827266516329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH6)) = q11EdgeS000G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 5 0 q11EdgeS000G018082P02AtanH6 q11EdgeS000G018082P02AtanH5 q11EdgeS000G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_396260ba777e5048 : q11EdgeS000G018082P02AtanH4 = N3.frac (13295022274353475523120975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanH4_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 4 2 = q11EdgeS000G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH4 = N3.frac (13295022274353475523120975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_396260ba777e5048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-351304600827266516329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-351304600827266516329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH5) = N3.frac (-351304600827266516329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-351304600827266516329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295022274353475523120975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH5)) = N3.frac (13295022274353475523120975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295022274353475523120975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295022274353475523120975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH5)) = q11EdgeS000G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 4 1 q11EdgeS000G018082P02AtanH5 q11EdgeS000G018082P02AtanH4 q11EdgeS000G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_582abcff72e96b81 : q11EdgeS000G018082P02AtanH3 = N3.frac (144655967878307819348994033797556762926764162449199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanH3_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 3 3 = q11EdgeS000G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH3 = N3.frac (144655967878307819348994033797556762926764162449199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_582abcff72e96b81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH4 = N3.frac (13295022274353475523120975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_396260ba777e5048
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-351304600827266516329 : Int) * (13295022274353475523120975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4670602493081364738680663050750859881879900775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH4) = N3.frac (-4670602493081364738680663050750859881879900775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4670602493081364738680663050750859881879900775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144655967878307819348994033797556762926764162449199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH4)) = N3.frac (144655967878307819348994033797556762926764162449199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144655967878307819348994033797556762926764162449199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144655967878307819348994033797556762926764162449199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH4)) = q11EdgeS000G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 3 2 q11EdgeS000G018082P02AtanH4 q11EdgeS000G018082P02AtanH3 q11EdgeS000G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9268497c13287d2e : q11EdgeS000G018082P02AtanH2 = N3.frac (1224170924356156486322394377792012530895508381619395891969066536029953152413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanH2_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 2 4 = q11EdgeS000G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH2 = N3.frac (1224170924356156486322394377792012530895508381619395891969066536029953152413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9268497c13287d2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH3 = N3.frac (144655967878307819348994033797556762926764162449199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_582abcff72e96b81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-351304600827266516329 : Int) * (144655967878307819348994033797556762926764162449199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-50818307052770815766158044566000114587591783081609201841312293166470471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH3) = N3.frac (-50818307052770815766158044566000114587591783081609201841312293166470471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-50818307052770815766158044566000114587591783081609201841312293166470471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224170924356156486322394377792012530895508381619395891969066536029953152413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH3)) = N3.frac (1224170924356156486322394377792012530895508381619395891969066536029953152413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224170924356156486322394377792012530895508381619395891969066536029953152413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224170924356156486322394377792012530895508381619395891969066536029953152413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH3)) = q11EdgeS000G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 2 3 q11EdgeS000G018082P02AtanH3 q11EdgeS000G018082P02AtanH2 q11EdgeS000G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c08fe6c9181bd7ab : q11EdgeS000G018082P02AtanH1 = N3.frac (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanH1_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 1 5 = q11EdgeS000G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH1 = N3.frac (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c08fe6c9181bd7ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH2 = N3.frac (1224170924356156486322394377792012530895508381619395891969066536029953152413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9268497c13287d2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-351304600827266516329 : Int) * (1224170924356156486322394377792012530895508381619395891969066536029953152413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-430056877925285427948263581636376179055287943157290927645534466940131581718698706193774090251877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH2) = N3.frac (-430056877925285427948263581636376179055287943157290927645534466940131581718698706193774090251877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-430056877925285427948263581636376179055287943157290927645534466940131581718698706193774090251877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH2)) = N3.frac (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH2)) = q11EdgeS000G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 1 4 q11EdgeS000G018082P02AtanH2 q11EdgeS000G018082P02AtanH1 q11EdgeS000G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d8b761779fe94307 : q11EdgeS000G018082P02AtanH0 = N3.frac (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanH0_exact : hsum (-q11EdgeS000G018082P02AtanDown ^ 2) 0 6 = q11EdgeS000G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge8 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (-351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P02AtanH0 = N3.frac (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8b761779fe94307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P02AtanH1 = N3.frac (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c08fe6c9181bd7ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-351304600827266516329 : Int) * (2466634969610725859738301807044196316187068435378776658361187522567723651694921136570327436321493403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-866540213385672722230174184221676984703429440893018079269830859884844522387326406227620236838871732500085229966565277587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH1) = N3.frac (-866540213385672722230174184221676984703429440893018079269830859884844522387326406227620236838871732500085229966565277587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-866540213385672722230174184221676984703429440893018079269830859884844522387326406227620236838871732500085229966565277587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH1)) = N3.frac (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P02AtanDown ^ 2)) * q11EdgeS000G018082P02AtanH1)) = q11EdgeS000G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P02AtanDown ^ 2) 0 5 q11EdgeS000G018082P02AtanH1 q11EdgeS000G018082P02AtanH0 q11EdgeS000G018082P02AtanH1_exact hBridge33
theorem q11EdgeS000G018082P02AtanP0_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8240baac0cef8581 : q11EdgeS000G018082P02AtanP1 = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP1_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP1 = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8240baac0cef8581
  have hBridge2 : q11EdgeS000G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP0 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351304600827266516329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (351304600827266516329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP0 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 0 q11EdgeS000G018082P02AtanP0 q11EdgeS000G018082P02AtanP1 q11EdgeS000G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b5fbc44b519bc09 : q11EdgeS000G018082P02AtanP2 = N3.frac (123414922562405065909075515839119623636241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP2_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP2 = N3.frac (123414922562405065909075515839119623636241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5fbc44b519bc09
  have hBridge2 : q11EdgeS000G018082P02AtanP1 = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8240baac0cef8581
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351304600827266516329 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123414922562405065909075515839119623636241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP1 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (123414922562405065909075515839119623636241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123414922562405065909075515839119623636241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123414922562405065909075515839119623636241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP1 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 1 q11EdgeS000G018082P02AtanP1 q11EdgeS000G018082P02AtanP2 q11EdgeS000G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7384219573a568d3 : q11EdgeS000G018082P02AtanP3 = N3.frac (43356230106913719768375551440038125186897342272454699582679289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP3_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP3 = N3.frac (43356230106913719768375551440038125186897342272454699582679289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7384219573a568d3
  have hBridge2 : q11EdgeS000G018082P02AtanP2 = N3.frac (123414922562405065909075515839119623636241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b5fbc44b519bc09
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123414922562405065909075515839119623636241 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (43356230106913719768375551440038125186897342272454699582679289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP2 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (43356230106913719768375551440038125186897342272454699582679289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43356230106913719768375551440038125186897342272454699582679289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (43356230106913719768375551440038125186897342272454699582679289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP2 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 2 q11EdgeS000G018082P02AtanP2 q11EdgeS000G018082P02AtanP3 q11EdgeS000G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a20f63872f6d06dd : q11EdgeS000G018082P02AtanP4 = N3.frac (15231243111084438999446285918981000776707575222396745632895662249656745519088610081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP4_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP4 = N3.frac (15231243111084438999446285918981000776707575222396745632895662249656745519088610081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a20f63872f6d06dd
  have hBridge2 : q11EdgeS000G018082P02AtanP3 = N3.frac (43356230106913719768375551440038125186897342272454699582679289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7384219573a568d3
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43356230106913719768375551440038125186897342272454699582679289 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15231243111084438999446285918981000776707575222396745632895662249656745519088610081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP3 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (15231243111084438999446285918981000776707575222396745632895662249656745519088610081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15231243111084438999446285918981000776707575222396745632895662249656745519088610081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15231243111084438999446285918981000776707575222396745632895662249656745519088610081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP3 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 3 q11EdgeS000G018082P02AtanP3 q11EdgeS000G018082P02AtanP4 q11EdgeS000G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9f3a98f17871cf9 : q11EdgeS000G018082P02AtanP5 = N3.frac (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP5_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP5 = N3.frac (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f3a98f17871cf9
  have hBridge2 : q11EdgeS000G018082P02AtanP4 = N3.frac (15231243111084438999446285918981000776707575222396745632895662249656745519088610081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a20f63872f6d06dd
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15231243111084438999446285918981000776707575222396745632895662249656745519088610081 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP4 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP4 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 4 q11EdgeS000G018082P02AtanP4 q11EdgeS000G018082P02AtanP5 q11EdgeS000G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83a24c585f29a53c : q11EdgeS000G018082P02AtanP6 = N3.frac (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanP6_exact : (q11EdgeS000G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P02AtanP6 = N3.frac (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_83a24c585f29a53c
  have hBridge2 : q11EdgeS000G018082P02AtanP5 = N3.frac (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f3a98f17871cf9
  have hBridge3 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18743121427 : Int) * (18743121427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (351304600827266516329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P02AtanDown ^ 2) = (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanDown) := pow_two q11EdgeS000G018082P02AtanDown
  have hBridge10 : (q11EdgeS000G018082P02AtanDown ^ 2) = N3.frac (351304600827266516329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5350805781242571836791781512686488197614042880558918726443030645983101935894147470673787832771500512649 : Int) * (351304600827266516329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P02AtanP5 * (q11EdgeS000G018082P02AtanDown ^ 2)) = N3.frac (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P02AtanP5 * (q11EdgeS000G018082P02AtanDown ^ 2)) = q11EdgeS000G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P02AtanDown ^ 2) 5 q11EdgeS000G018082P02AtanP5 q11EdgeS000G018082P02AtanP6 q11EdgeS000G018082P02AtanP5_exact hBridge19
def q11EdgeS000G018082P02AtanSeries : QI := ⟨((2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Rat) / (45045 * 2 ^ 520)), ((2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P02AtanShifted : QI := ⟨((2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Rat) / (45045 * 2 ^ 520)), ((2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G018082P02AtanPositive : QI := ⟨((4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G018082P02AtanValue : QI := ⟨((854183759985 : Rat) / 549755813888), ((427091879993 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b7569494acf3fd0a : q11EdgeS000G018082P02AtanSeries.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52a4c2c1ffd2224a : q11EdgeS000G018082P02AtanSeries.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanSeries_exact : atser q11EdgeS000G018082P02AtanRatio = q11EdgeS000G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P02AtanRatio q11EdgeS000G018082P02AtanDown q11EdgeS000G018082P02AtanUp q11EdgeS000G018082P02AtanH0 q11EdgeS000G018082P02AtanP6 q11EdgeS000G018082P02AtanSeries
    q11EdgeS000G018082P02AtanDown_exact q11EdgeS000G018082P02AtanUp_exact q11EdgeS000G018082P02AtanH0_exact q11EdgeS000G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02AtanDown = N3.frac (18743121427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P02AtanUp = N3.frac (4685780357) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G018082P02AtanH0 = N3.frac (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8b761779fe94307
  have hBridge7 : q11EdgeS000G018082P02AtanP6 = N3.frac (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_83a24c585f29a53c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18743121427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18743121427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18743121427 : Int) * (8946629287357752590435529756806214467567727142712366453878964839553459165765967412985493528878838714192904405655603499270253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (167687759095300832792356933046890657473826063182261642579574833148814057601837648685712161801298805190866155577006241929788457868011031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) = N3.frac (167687759095300832792356933046890657473826063182261642579574833148814057601837648685712161801298805190866155577006241929788457868011031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18743121427 : Int) * (1879762689083651660297017743932985505405379297726742103115179239130402528331946335434514024840350029787697935573175829545521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) = N3.frac (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat)) = N3.frac (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((167687759095300832792356933046890657473826063182261642579574833148814057601837648685712161801298805190866155577006241929788457868011031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) - ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat))) = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((167687759095300832792356933046890657473826063182261642579574833148814057601837648685712161801298805190866155577006241929788457868011031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35232620335438930429517158460509539878443989036284312303801159445890604475913477928296769174317174897493889437245257417193154326978467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2635386800847151615107536708340289201470724704500247956370134345009583097023648619271131586248030608582768096499225474538188487311393113819248926667389354145083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) + ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat))) = N3.frac (2635386800847151615107536708340289201470724704500247956370134345009583097023648619271131586248030608582768096499225474538188487311393113819248926667389354145083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4685780357 : Int) * 1099511627776 - (18743121427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082P02AtanUp - q11EdgeS000G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2635386800847151615107536708340289201470724704500247956370134345009583097023648619271131586248030608582768096499225474538188487311393113819248926667389354145083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) + ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P02AtanUp - q11EdgeS000G018082P02AtanDown)) = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P02AtanSeries.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7569494acf3fd0a
  have hBridge52 : q11EdgeS000G018082P02AtanSeries.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a4c2c1ffd2224a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) - ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat))) = q11EdgeS000G018082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanH0) + ((q11EdgeS000G018082P02AtanDown * q11EdgeS000G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P02AtanUp - q11EdgeS000G018082P02AtanDown)) = q11EdgeS000G018082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_702a61b5afbff98b : q11EdgeS000G018082P02AtanShifted.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aaa9a78c9d31b95f : q11EdgeS000G018082P02AtanShifted.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanShifted_exact : atanS q11EdgeS000G018082P02AtanReduced = q11EdgeS000G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P02AtanReduced q11EdgeS000G018082P02AtanRatio q11EdgeS000G018082P02AtanIndex q11EdgeS000G018082P02AtanSeries q11EdgeS000G018082P02AtanShifted
    q11EdgeS000G018082P02AtanIndex_exact q11EdgeS000G018082P02AtanRatio_exact q11EdgeS000G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02AtanSeries.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7569494acf3fd0a
  have hBridge5 : q11EdgeS000G018082P02AtanSeries.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a4c2c1ffd2224a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P02AtanSeries.lo) = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P02AtanSeries.hi) = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P02AtanShifted.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_702a61b5afbff98b
  have hBridge17 : q11EdgeS000G018082P02AtanShifted.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaa9a78c9d31b95f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P02AtanSeries.lo) = q11EdgeS000G018082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P02AtanSeries.hi) = q11EdgeS000G018082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cfc080fc2a281e17 : q11EdgeS000G018082P02AtanPositive.lo = N3.frac (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c146ac69c053925f : q11EdgeS000G018082P02AtanPositive.hi = N3.frac (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P02AtanPositive_exact : atanP q11EdgeS000G018082P02AtanMagnitude = q11EdgeS000G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P02AtanMagnitude q11EdgeS000G018082P02AtanReduced q11EdgeS000G018082P02AtanShifted q11EdgeS000G018082P02AtanPositive
    q11EdgeS000G018082P02AtanReduced_exact q11EdgeS000G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02AtanMagnitude = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (15250152585513959429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14990186747513959428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P02AtanShifted.lo = N3.frac (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_702a61b5afbff98b
  have hBridge24 : q11EdgeS000G018082P02AtanShifted.hi = N3.frac (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaa9a78c9d31b95f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2635386800987770778556520578402873248686757880742693559706477970500033822269973489246267928606349796995263092340119878650552248639718567883722467479011195123003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P02AtanShifted.hi) = N3.frac (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2635386800847151615107292546281364609682848150592116625258776728165561646739383277236171564359012528180724999888847456516148854657593004185347778107903393368773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P02AtanShifted.lo) = N3.frac (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P02AtanPositive.lo = N3.frac (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfc080fc2a281e17
  have hBridge46 : q11EdgeS000G018082P02AtanPositive.hi = N3.frac (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c146ac69c053925f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P02AtanShifted.hi) = q11EdgeS000G018082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P02AtanShifted.lo) = q11EdgeS000G018082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P02AtanValue_exact : atanI q11EdgeS000G018082P02AtanArgument = q11EdgeS000G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P02AtanArgument q11EdgeS000G018082P02AtanMagnitude q11EdgeS000G018082P02AtanPositive q11EdgeS000G018082P02AtanValue
    q11EdgeS000G018082P02AtanMagnitude_exact q11EdgeS000G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02AtanArgument = N3.frac (15250152585513959429) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (15250152585513959429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15250152585513959429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P02AtanPositive.lo = N3.frac (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfc080fc2a281e17
  have hBridge10 : q11EdgeS000G018082P02AtanPositive.hi = N3.frac (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c146ac69c053925f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708367519970 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 786931007407207403393429673017715676831860226075059189002907199207688462660219020351553519965919092047191046778602945469532315420659404474895565147821717440112748749737951232 rfl
  have hInt13 : (4582008581574138059804474543398342271328842383237307446745508469376194538658023905021876296492523593859284845402433932964181000703035771348042869197530178863124569548235843057 : Int) * 1099511627776 < ((1708367519970 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2162066591246426807301452924854268399400112593205137879842589994310118474520752286142784506210487963130042766951915922502671511001528746126848105357447120959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P02AtanPositive.lo) = N3.frac (1708367519970) 1099511627776 := root129_rdn_cert (1708367519970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708367519972 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 786931023624613602911270413285061150944518825726358213312426703315047549917241724305307662960668949917646952113622536020310288276203327070705839646733493945878453218101428223 rfl
  have hInt17 : (4582008581576820157510740756979865535747106944583116054383437537466096656500622328565951849356363807844426405765922330051407566538010035527731896778644488027278116697148905999 : Int) * 1099511627776 ≤ (1708367519972 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2162066575029020607783612184586922925287453993553838855533070490202759387263729582189030363215738105259586861616896331951893538145984823531037830858535344454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G018082P02AtanPositive.hi) = N3.frac (1708367519972) 1099511627776 := root129_rup_cert (1708367519972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P02AtanValue.lo = N3.frac (854183759985) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G018082P02AtanValue.hi = N3.frac (427091879993) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708367519970 : Int) * 549755813888 = (854183759985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P02AtanPositive.lo) = q11EdgeS000G018082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708367519972 : Int) * 274877906944 = (427091879993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P02AtanPositive.hi) = q11EdgeS000G018082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P02 : EV := ⟨⟨((-86027716389 : Rat) / 137438953472), ((-688221731109 : Rat) / 1099511627776)⟩, ⟨((1418572086479 : Rat) / 2199023255552), ((1418572086481 : Rat) / 2199023255552)⟩, ⟨((854183759985 : Rat) / 549755813888), ((427091879993 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G018082P02AtU_exact : edge q11EdgeS000G018082P02U q11EdgeS000G018082Y = q11EdgeS000G018082P02 := by
  refine q11Edge082_exact q11EdgeS000G018082P02U q11EdgeS000G018082Y q11EdgeS000G018082P02LogArgument q11EdgeS000G018082P02AtanArgument q11EdgeS000G018082P02LogValue q11EdgeS000G018082P02AtanValue q11EdgeS000G018082P02
    q11EdgeS000G018082P02LogArgument_exact q11EdgeS000G018082P02AtanArgument_exact q11EdgeS000G018082P02LogValue_exact q11EdgeS000G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P02U = N3.frac (15250152585513959429) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (15250152585513959429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15250152585513959429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P02LogValue.lo = N3.frac (1418572086479) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G018082P02LogValue.hi = N3.frac (1418572086481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418572086479 : Int) * (2199023255552 : Int) = (1418572086479 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) = N3.frac (1418572086479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418572086481 : Int) * (2199023255552 : Int) = (1418572086481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) = N3.frac (1418572086481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P02AtanValue.lo = N3.frac (854183759985) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G018082P02AtanValue.hi = N3.frac (427091879993) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418572086479 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780451169073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780451169073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15250152585513959429 : Int) * (-780451169073 : Int) * (17595728475687924425251880960000 : Int) = (-11901999413906003240924141539317 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (-11901999413906003240924141539317) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (854183759985 : Int) * (6873331435815595478614016 : Int) = (346966557766392800671875 : Int) * 1600322182247321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.lo) = N3.frac (346966557766392800671875) (6873331435815595478614016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6873331435815595478614016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-11901999413906003240924141539317 : Int) * 6873331435815595478614016 + (346966557766392800671875 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (-11013765026024037671204141539317 : Int) * 17595728475687924425251880960000 * 6873331435815595478614016 := rfl
  have hBridge57 : ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.lo)) = N3.frac (-11013765026024037671204141539317) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418572086481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780451169071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780451169071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15250152585513959429 : Int) * (-780451169071 : Int) * (17595728475687924425251880960000 : Int) = (-11901999413875502935753113620459 : Int) * 8001610911236605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (-11901999413875502935753113620459) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3436665717907797739307008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (427091879993 : Int) * (3436665717907797739307008 : Int) = (173483278883399498646875 : Int) * 1600322182247321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.hi) = N3.frac (173483278883399498646875) (3436665717907797739307008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3436665717907797739307008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17595728475687924425251880960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11901999413875502935753113620459 : Int) * 3436665717907797739307008 + (173483278883399498646875 : Int) * 17595728475687924425251880960000) * (17595728475687924425251880960000 : Int) = (-11013765025992497502681113620459 : Int) * 17595728475687924425251880960000 * 3436665717907797739307008 := rfl
  have hBridge77 : ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.hi)) = N3.frac (-11013765025992497502681113620459) (17595728475687924425251880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-688221731112 : Int) * 17595728475687924425251880960000 ≤ (-11013765026024037671204141539317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8587691851467215038219454251008 rfl
  have hInt80 : (-11013765026024037671204141539317 : Int) * 1099511627776 < ((-688221731112 : Int)+1) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9008036624220709387032426708991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.lo))) = N3.frac (-688221731112) 1099511627776 := root129_rdn_cert (-688221731112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17595728475687924425251880960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-688221731109 : Int)-1) * 17595728475687924425251880960000 < (-11013765025992497502681113620459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8075016933175150991568919330815 rfl
  have hInt84 : (-11013765025992497502681113620459 : Int) * 1099511627776 ≤ (-688221731109 : Int) * 17595728475687924425251880960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9520711542512773433682961629184 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.hi))) = N3.frac (-688221731109) 1099511627776 := root129_rup_cert (-688221731109 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P02.g.lo = N3.frac (-86027716389) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-688221731112 : Int) * 137438953472 = (-86027716389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.lo))) = q11EdgeS000G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P02.g.hi = N3.frac (-688221731109) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-688221731109 : Int) * 1099511627776 = (-688221731109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P02AtanValue.hi))) = q11EdgeS000G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P02.l.lo = N3.frac (1418572086479) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418572086479 : Int) * 2199023255552 = (1418572086479 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.lo) = q11EdgeS000G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P02.l.hi = N3.frac (1418572086481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418572086481 : Int) * 2199023255552 = (1418572086481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P02LogValue.hi) = q11EdgeS000G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P02.a.lo = N3.frac (854183759985) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854183759985 : Int) * 549755813888 = (854183759985 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G018082P02AtanValue.lo = q11EdgeS000G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P02.a.hi = N3.frac (427091879993) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427091879993 : Int) * 274877906944 = (427091879993 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G018082P02AtanValue.hi = q11EdgeS000G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P02_exact : edge (q11EdgeS000G018082X - pinnedEdge 2) q11EdgeS000G018082Y = q11EdgeS000G018082P02 := by
  rw [q11EdgeS000G018082P02U_exact]
  exact q11EdgeS000G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
