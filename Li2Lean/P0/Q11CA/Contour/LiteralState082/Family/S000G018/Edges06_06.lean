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
def q11EdgeS000G018082P06U : Rat := ((11249347129895656929 : Rat) / 8001610911236605000)
def q11EdgeS000G018082P06LogArgument : Rat := ((126615393085818696291432415016465711041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082P06AtanArgument : Rat := ((11249347129895656929 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082P06U_exact : q11EdgeS000G018082X - pinnedEdge 6 = q11EdgeS000G018082P06U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (32 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (11249347129895656929 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 6) = N3.frac (11249347129895656929) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P06U = N3.frac (11249347129895656929) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11249347129895656929 : Int) * 8001610911236605000 = (11249347129895656929 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 6) = q11EdgeS000G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P06LogArgument_exact : q11EdgeS000G018082P06U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P06LogArgument := by
  have hBridge1 : q11EdgeS000G018082P06U = N3.frac (11249347129895656929) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11249347129895656929 : Int) * (11249347129895656929 : Int) * (64025777174820692220250291926025000000 : Int) = (126547810848891654047432415016465711041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082P06U * q11EdgeS000G018082P06U) = N3.frac (126547810848891654047432415016465711041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06U ^ 2) = (q11EdgeS000G018082P06U * q11EdgeS000G018082P06U) := pow_two q11EdgeS000G018082P06U
  have hBridge8 : (q11EdgeS000G018082P06U ^ 2) = N3.frac (126547810848891654047432415016465711041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((126547810848891654047432415016465711041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P06U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P06LogArgument = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 = (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P06U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P06AtanArgument_exact : q11EdgeS000G018082P06U / q11EdgeS000G018082Y = q11EdgeS000G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P06U = N3.frac (11249347129895656929) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11249347129895656929 : Int) * 1600322182247321 * (259965838000000000 : Int) = (11249347129895656929 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P06U / q11EdgeS000G018082Y) = N3.frac (11249347129895656929) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P06AtanArgument = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11249347129895656929 : Int) * 259965838000000000 = (11249347129895656929 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P06U / q11EdgeS000G018082Y) = q11EdgeS000G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P06LogK : Int := 1
def q11EdgeS000G018082P06LogDown : Rat := ((271795015805 : Rat) / 274877906944)
def q11EdgeS000G018082P06LogUp : Rat := ((1087180063221 : Rat) / 1099511627776)
def q11EdgeS000G018082P06LogY : Rat := ((-3082891139 : Rat) / 546672922749)
theorem q11EdgeS000G018082P06LogK_exact : logRed q11EdgeS000G018082P06LogArgument = q11EdgeS000G018082P06LogK := by
  have hBridge1 : q11EdgeS000G018082P06LogArgument = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18457109847230965119648511997523533439 : Int) * 126615393085818696291432415016465711041 + (36500208535607338157135461559292834955 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P06LogArgument.num = (126615393085818696291432415016465711041 : Int) ∧ q11EdgeS000G018082P06LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (-18457109847230965119648511997523533439) (36500208535607338157135461559292834955) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 126615393085818696291432415016465711041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126615393085818696291432415016465711041 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126615393085818696291432415016465711041 = 126 := N3.log2 hInt5 hInt6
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
  have hInt21 : (126615393085818696291432415016465711041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P06LogArgument / pow2z (1 : Int)) = N3.frac (126615393085818696291432415016465711041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (126615393085818696291432415016465711041 : Int) * 3 ≤ (4 : Int) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132360038141109448887705090358802866877 rfl
  have hBridge42 : (q11EdgeS000G018082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128051554349641384440500583852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128051554349641384440500583852049999999 rfl
  have hInt45 : (2 : Int) * 128051554349641384440500583852050000000 ≤ (126615393085818696291432415016465711041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123743070558173319993296077345297133123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126615393085818696291432415016465711041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G018082P06LogDown_exact : rdn (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK) = q11EdgeS000G018082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogArgument = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128051554349641384440500583852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126615393085818696291432415016465711041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK) = N3.frac (126615393085818696291432415016465711041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128051554349641384440500583852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087180063220 : Int) * 128051554349641384440500583852050000000 ≤ (126615393085818696291432415016465711041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24224100655280036726369662578165474816 rfl
  have hInt18 : (126615393085818696291432415016465711041 : Int) * 1099511627776 < ((1087180063220 : Int)+1) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103827453694361347714130921273884525183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK)) = N3.frac (1087180063220) 1099511627776 := root129_rdn_cert (1087180063220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P06LogDown = N3.frac (271795015805) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087180063220 : Int) * 274877906944 = (271795015805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK)) = q11EdgeS000G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P06LogUp_exact : rup (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK) = q11EdgeS000G018082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogArgument = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128051554349641384440500583852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126615393085818696291432415016465711041 : Int) * 1 * (128051554349641384440500583852050000000 : Int) = (126615393085818696291432415016465711041 : Int) * 64025777174820692220250291926025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK) = N3.frac (126615393085818696291432415016465711041) (128051554349641384440500583852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128051554349641384440500583852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087180063221 : Int)-1) * 128051554349641384440500583852050000000 < (126615393085818696291432415016465711041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24224100655280036726369662578165474815 rfl
  have hInt18 : (126615393085818696291432415016465711041 : Int) * 1099511627776 ≤ (1087180063221 : Int) * 128051554349641384440500583852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103827453694361347714130921273884525184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK)) = N3.frac (1087180063221) 1099511627776 := root129_rup_cert (1087180063221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P06LogUp = N3.frac (1087180063221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087180063221 : Int) * 1099511627776 = (1087180063221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P06LogArgument / pow2z q11EdgeS000G018082P06LogK)) = q11EdgeS000G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P06LogY_exact : logCoordinate q11EdgeS000G018082P06LogDown = q11EdgeS000G018082P06LogY := by
  have hBridge1 : q11EdgeS000G018082P06LogDown = N3.frac (271795015805) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271795015805 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3082891139 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P06LogDown - (1 : Rat)) = N3.frac (-3082891139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271795015805 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546672922749 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P06LogDown + (1 : Rat)) = N3.frac (546672922749) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3082891139 : Int) * 274877906944 * (546672922749 : Int) = (-3082891139 : Int) * 274877906944 * (546672922749 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P06LogDown - (1 : Rat)) / (q11EdgeS000G018082P06LogDown + (1 : Rat))) = N3.frac (-3082891139) (546672922749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P06LogDown = ((q11EdgeS000G018082P06LogDown - (1 : Rat)) / (q11EdgeS000G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P06LogDown = N3.frac (-3082891139) (546672922749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt23 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3082891139 : Int) * 546672922749 = (-3082891139 : Int) * 546672922749 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P06LogDown = q11EdgeS000G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P06LogH0 : Rat := ((917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092 : Rat) / 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385)
def q11EdgeS000G018082P06LogH1 : Rat := ((1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267 : Rat) / 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385)
def q11EdgeS000G018082P06LogH2 : Rat := ((2055256219425677407897374993959492513896402056506095646361454789686523232 : Rat) / 10276047659926495248922764760991612969685868543009942940271739358378135385)
def q11EdgeS000G018082P06LogH3 : Rat := ((982457293887669212366643850114932022898129284711 : Rat) / 6877030947520301248842972655629023077017597418077)
def q11EdgeS000G018082P06LogH4 : Rat := ((365272185232916629038100 : Rat) / 3287364129136275338887011)
def q11EdgeS000G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P06LogP1 : Rat := ((9504217774924717321 : Rat) / 298851284466934121717001)
def q11EdgeS000G018082P06LogP2 : Rat := ((90330155513194944673202829031757417041 : Rat) / 89312090227536379855103540982195104896332434001)
def q11EdgeS000G018082P06LogP3 : Rat := ((858517469640221344101675958579659394049270429342033267161 : Rat) / 26691032882925961685513674703874319401781476735090760883822699632151001)
def q11EdgeS000G018082P06LogP4 : Rat := ((8159536995037983058462723023886007551817035446242888396476551515115997195681 : Rat) / 7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001)
def q11EdgeS000G018082P06LogP5 : Rat := ((77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601 : Rat) / 2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001)
def q11EdgeS000G018082P06LogP6 : Rat := ((737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921 : Rat) / 712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001)
theorem q11EdgeS000G018082P06LogH6_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 6 0 = q11EdgeS000G018082P06LogH6 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P06LogH5_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 5 1 = q11EdgeS000G018082P06LogH5 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298851284466934121717001 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH6)) = q11EdgeS000G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 5 0 q11EdgeS000G018082P06LogH6 q11EdgeS000G018082P06LogH5 q11EdgeS000G018082P06LogH6_exact hBridge32
theorem q11EdgeS000G018082P06LogH4_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 4 2 = q11EdgeS000G018082P06LogH4 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH4 = N3.frac (365272185232916629038100) (3287364129136275338887011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (1 : Int) * (3287364129136275338887011 : Int) = (9504217774924717321 : Int) * 298851284466934121717001 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH5) = N3.frac (9504217774924717321) (3287364129136275338887011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3287364129136275338887011 + (9504217774924717321 : Int) * 9) * (3287364129136275338887011 : Int) = (365272185232916629038100 : Int) * 9 * 3287364129136275338887011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH5)) = N3.frac (365272185232916629038100) (3287364129136275338887011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365272185232916629038100 : Int) * 3287364129136275338887011 = (365272185232916629038100 : Int) * 3287364129136275338887011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH5)) = q11EdgeS000G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 4 1 q11EdgeS000G018082P06LogH5 q11EdgeS000G018082P06LogH4 q11EdgeS000G018082P06LogH5_exact hBridge32
theorem q11EdgeS000G018082P06LogH3_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 3 3 = q11EdgeS000G018082P06LogH3 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH3 = N3.frac (982457293887669212366643850114932022898129284711) (6877030947520301248842972655629023077017597418077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH4 = N3.frac (365272185232916629038100) (3287364129136275338887011) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3287364129136275338887011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (982432992502900178406138950804146153859656774011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (365272185232916629038100 : Int) * (982432992502900178406138950804146153859656774011 : Int) = (3471626395576280072128472969409862638930100 : Int) * 298851284466934121717001 * 3287364129136275338887011 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH4) = N3.frac (3471626395576280072128472969409862638930100) (982432992502900178406138950804146153859656774011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (982432992502900178406138950804146153859656774011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6877030947520301248842972655629023077017597418077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 982432992502900178406138950804146153859656774011 + (3471626395576280072128472969409862638930100 : Int) * 7) * (6877030947520301248842972655629023077017597418077 : Int) = (982457293887669212366643850114932022898129284711 : Int) * 7 * 982432992502900178406138950804146153859656774011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH4)) = N3.frac (982457293887669212366643850114932022898129284711) (6877030947520301248842972655629023077017597418077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6877030947520301248842972655629023077017597418077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6877030947520301248842972655629023077017597418077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (982457293887669212366643850114932022898129284711 : Int) * 6877030947520301248842972655629023077017597418077 = (982457293887669212366643850114932022898129284711 : Int) * 6877030947520301248842972655629023077017597418077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH4)) = q11EdgeS000G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 3 2 q11EdgeS000G018082P06LogH4 q11EdgeS000G018082P06LogH3 q11EdgeS000G018082P06LogH4_exact hBridge32
theorem q11EdgeS000G018082P06LogH2_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 2 4 = q11EdgeS000G018082P06LogH2 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH2 = N3.frac (2055256219425677407897374993959492513896402056506095646361454789686523232) (10276047659926495248922764760991612969685868543009942940271739358378135385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH3 = N3.frac (982457293887669212366643850114932022898129284711) (6877030947520301248842972655629023077017597418077) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6877030947520301248842972655629023077017597418077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2055209531985299049784552952198322593937173708601988588054347871675627077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (982457293887669212366643850114932022898129284711 : Int) * (2055209531985299049784552952198322593937173708601988588054347871675627077 : Int) = (9337488075671622564408352233983991845669580821411661421383602179231 : Int) * 298851284466934121717001 * 6877030947520301248842972655629023077017597418077 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH3) = N3.frac (9337488075671622564408352233983991845669580821411661421383602179231) (2055209531985299049784552952198322593937173708601988588054347871675627077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2055209531985299049784552952198322593937173708601988588054347871675627077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10276047659926495248922764760991612969685868543009942940271739358378135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2055209531985299049784552952198322593937173708601988588054347871675627077 + (9337488075671622564408352233983991845669580821411661421383602179231 : Int) * 5) * (10276047659926495248922764760991612969685868543009942940271739358378135385 : Int) = (2055256219425677407897374993959492513896402056506095646361454789686523232 : Int) * 5 * 2055209531985299049784552952198322593937173708601988588054347871675627077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH3)) = N3.frac (2055256219425677407897374993959492513896402056506095646361454789686523232) (10276047659926495248922764760991612969685868543009942940271739358378135385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10276047659926495248922764760991612969685868543009942940271739358378135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10276047659926495248922764760991612969685868543009942940271739358378135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2055256219425677407897374993959492513896402056506095646361454789686523232 : Int) * 10276047659926495248922764760991612969685868543009942940271739358378135385 = (2055256219425677407897374993959492513896402056506095646361454789686523232 : Int) * 10276047659926495248922764760991612969685868543009942940271739358378135385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH3)) = q11EdgeS000G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 2 3 q11EdgeS000G018082P06LogH3 q11EdgeS000G018082P06LogH2 q11EdgeS000G018082P06LogH3_exact hBridge32
theorem q11EdgeS000G018082P06LogH1_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 1 5 = q11EdgeS000G018082P06LogH1 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH1 = N3.frac (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267) (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH2 = N3.frac (2055256219425677407897374993959492513896402056506095646361454789686523232) (10276047659926495248922764760991612969685868543009942940271739358378135385) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10276047659926495248922764760991612969685868543009942940271739358378135385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (2055256219425677407897374993959492513896402056506095646361454789686523232 : Int) * (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) = (19533602692690098317324379956774036233940739520065222762723764426909213860619865760899301472 : Int) * 298851284466934121717001 * 10276047659926495248922764760991612969685868543009942940271739358378135385 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH2) = N3.frac (19533602692690098317324379956774036233940739520065222762723764426909213860619865760899301472) (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 + (19533602692690098317324379956774036233940739520065222762723764426909213860619865760899301472 : Int) * 3) * (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) = (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267 : Int) * 3 * 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH2)) = N3.frac (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267) (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267 : Int) * 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 = (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267 : Int) * 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH2)) = q11EdgeS000G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 1 4 q11EdgeS000G018082P06LogH2 q11EdgeS000G018082P06LogH1 q11EdgeS000G018082P06LogH2_exact hBridge32
theorem q11EdgeS000G018082P06LogH0_exact : hsum (q11EdgeS000G018082P06LogY ^ 2) 0 6 = q11EdgeS000G018082P06LogH0 := by
  have hBridge1 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt2 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge6 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge8 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P06LogH0 = N3.frac (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092) (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P06LogH1 = N3.frac (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267) (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385) := rfl
  have hInt19 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9504217774924717321 : Int) * (1023689547740181269955080423557850450622213953240169677754956206580178287179280740969245244028267 : Int) * (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) = (9729368395636875816010969571185210329649515970834042012023576169169942630919341380278583769154397985267468308512707 : Int) * 298851284466934121717001 * 3071010042412465739570289297533681029757940037501948837596580448447254133896260363310453034180385 := rfl
  have hBridge23 : ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH1) = N3.frac (9729368395636875816010969571185210329649515970834042012023576169169942630919341380278583769154397985267468308512707) (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 + (9729368395636875816010969571185210329649515970834042012023576169169942630919341380278583769154397985267468308512707 : Int) * 1) * (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) = (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092 : Int) * 1 * 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH1)) = N3.frac (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092) (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092 : Int) * 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 = (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092 : Int) * 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P06LogY ^ 2) * q11EdgeS000G018082P06LogH1)) = q11EdgeS000G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 0 5 q11EdgeS000G018082P06LogH1 q11EdgeS000G018082P06LogH0 q11EdgeS000G018082P06LogH1_exact hBridge32
theorem q11EdgeS000G018082P06LogP0_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P06LogP0 := by
  have hBridge1 : q11EdgeS000G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P06LogP1_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P06LogP1 := by
  have hBridge1 : q11EdgeS000G018082P06LogP1 = N3.frac (9504217774924717321) (298851284466934121717001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9504217774924717321 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 1 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP0 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9504217774924717321 : Int) * 298851284466934121717001 = (9504217774924717321 : Int) * 298851284466934121717001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP0 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 0 q11EdgeS000G018082P06LogP0 q11EdgeS000G018082P06LogP1 q11EdgeS000G018082P06LogP0_exact hBridge19
theorem q11EdgeS000G018082P06LogP2_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P06LogP2 := by
  have hBridge1 : q11EdgeS000G018082P06LogP2 = N3.frac (90330155513194944673202829031757417041) (89312090227536379855103540982195104896332434001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP1 = N3.frac (9504217774924717321) (298851284466934121717001) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89312090227536379855103540982195104896332434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9504217774924717321 : Int) * (9504217774924717321 : Int) * (89312090227536379855103540982195104896332434001 : Int) = (90330155513194944673202829031757417041 : Int) * 298851284466934121717001 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP1 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (90330155513194944673202829031757417041) (89312090227536379855103540982195104896332434001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89312090227536379855103540982195104896332434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89312090227536379855103540982195104896332434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90330155513194944673202829031757417041 : Int) * 89312090227536379855103540982195104896332434001 = (90330155513194944673202829031757417041 : Int) * 89312090227536379855103540982195104896332434001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP1 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 1 q11EdgeS000G018082P06LogP1 q11EdgeS000G018082P06LogP2 q11EdgeS000G018082P06LogP1_exact hBridge19
theorem q11EdgeS000G018082P06LogP3_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P06LogP3 := by
  have hBridge1 : q11EdgeS000G018082P06LogP3 = N3.frac (858517469640221344101675958579659394049270429342033267161) (26691032882925961685513674703874319401781476735090760883822699632151001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP2 = N3.frac (90330155513194944673202829031757417041) (89312090227536379855103540982195104896332434001) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (89312090227536379855103540982195104896332434001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26691032882925961685513674703874319401781476735090760883822699632151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90330155513194944673202829031757417041 : Int) * (9504217774924717321 : Int) * (26691032882925961685513674703874319401781476735090760883822699632151001 : Int) = (858517469640221344101675958579659394049270429342033267161 : Int) * 89312090227536379855103540982195104896332434001 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP2 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (858517469640221344101675958579659394049270429342033267161) (26691032882925961685513674703874319401781476735090760883822699632151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26691032882925961685513674703874319401781476735090760883822699632151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26691032882925961685513674703874319401781476735090760883822699632151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (858517469640221344101675958579659394049270429342033267161 : Int) * 26691032882925961685513674703874319401781476735090760883822699632151001 = (858517469640221344101675958579659394049270429342033267161 : Int) * 26691032882925961685513674703874319401781476735090760883822699632151001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP2 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 2 q11EdgeS000G018082P06LogP2 q11EdgeS000G018082P06LogP3 q11EdgeS000G018082P06LogP2_exact hBridge19
theorem q11EdgeS000G018082P06LogP4_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P06LogP4 := by
  have hBridge1 : q11EdgeS000G018082P06LogP4 = N3.frac (8159536995037983058462723023886007551817035446242888396476551515115997195681) (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP3 = N3.frac (858517469640221344101675958579659394049270429342033267161) (26691032882925961685513674703874319401781476735090760883822699632151001) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (26691032882925961685513674703874319401781476735090760883822699632151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (858517469640221344101675958579659394049270429342033267161 : Int) * (9504217774924717321 : Int) * (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 : Int) = (8159536995037983058462723023886007551817035446242888396476551515115997195681 : Int) * 26691032882925961685513674703874319401781476735090760883822699632151001 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP3 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (8159536995037983058462723023886007551817035446242888396476551515115997195681) (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8159536995037983058462723023886007551817035446242888396476551515115997195681 : Int) * 7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 = (8159536995037983058462723023886007551817035446242888396476551515115997195681 : Int) * 7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP3 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 3 q11EdgeS000G018082P06LogP3 q11EdgeS000G018082P06LogP4 q11EdgeS000G018082P06LogP3_exact hBridge19
theorem q11EdgeS000G018082P06LogP5_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P06LogP5 := by
  have hBridge1 : q11EdgeS000G018082P06LogP5 = N3.frac (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601) (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP4 = N3.frac (8159536995037983058462723023886007551817035446242888396476551515115997195681) (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8159536995037983058462723023886007551817035446242888396476551515115997195681 : Int) * (9504217774924717321 : Int) * (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 : Int) = (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601 : Int) * 7976649460811599323559192980606963713656987110394672305445663502460400347782494450157020868001 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP4 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601) (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601 : Int) * 2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 = (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601 : Int) * 2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP4 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 4 q11EdgeS000G018082P06LogP4 q11EdgeS000G018082P06LogP5 q11EdgeS000G018082P06LogP4_exact hBridge19
theorem q11EdgeS000G018082P06LogP6_exact : (q11EdgeS000G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P06LogP6 := by
  have hBridge1 : q11EdgeS000G018082P06LogP6 = N3.frac (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921) (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001) := rfl
  have hBridge2 : q11EdgeS000G018082P06LogP5 = N3.frac (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601) (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001) := rfl
  have hBridge3 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hInt4 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge8 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge10 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge9.trans hBridge8
  have hInt11 : (2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77550016543395813580004207267121455136890582196871699118902563157483872775302072165127647090601 : Int) * (9504217774924717321 : Int) * (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 : Int) = (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921 : Int) * 2383831937106023950167649989059862097628146507916392126797916421108632641548819569779822543048736517519738081498585001 * 298851284466934121717001 := rfl
  have hBridge15 : (q11EdgeS000G018082P06LogP5 * (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921) (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921 : Int) * 712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 = (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921 : Int) * 712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 := rfl
  have hBridge19 : (q11EdgeS000G018082P06LogP5 * (q11EdgeS000G018082P06LogY ^ 2)) = q11EdgeS000G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06LogY ^ 2) 5 q11EdgeS000G018082P06LogP5 q11EdgeS000G018082P06LogP6 q11EdgeS000G018082P06LogP5_exact hBridge19
def q11EdgeS000G018082P06LogPositive : QI := ⟨((93715268313 : Rat) / 137438953472), ((374861073253 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P06LogPositive_exact : logPos q11EdgeS000G018082P06LogArgument q11EdgeS000G018082P06LogK = q11EdgeS000G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P06LogArgument q11EdgeS000G018082P06LogK q11EdgeS000G018082P06LogDown q11EdgeS000G018082P06LogUp q11EdgeS000G018082P06LogY q11EdgeS000G018082P06LogH0 q11EdgeS000G018082P06LogP6 q11EdgeS000G018082P06LogPositive
    q11EdgeS000G018082P06LogDown_exact q11EdgeS000G018082P06LogUp_exact q11EdgeS000G018082P06LogY_exact q11EdgeS000G018082P06LogH0_exact q11EdgeS000G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06LogDown = N3.frac (271795015805) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G018082P06LogUp = N3.frac (1087180063221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P06LogY = N3.frac (-3082891139) (546672922749) := rfl
  have hBridge7 : q11EdgeS000G018082P06LogH0 = N3.frac (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092) (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385) := rfl
  have hBridge8 : q11EdgeS000G018082P06LogP6 = N3.frac (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921) (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271795015805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271795015804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546672922749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546672922748 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3082891139 : Int) * 1 < (0 : Int) * 546672922749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082891138 rfl
  have hBridge16 : q11EdgeS000G018082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P06LogY) = N3.frac (3082891139) (546672922749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3082891139) (546672922749))
  have hInt18 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3082891139 : Int) * (917785025154214857690361256757618092797166055063781802859209845702992736938926453706611957657532713643084428845263738092 : Int) * (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) = (-2829431321554821093275760724166964689030462955467718999864102897859313534490374348304807709973850799492889394315939580281843566788 : Int) * 546672922749 * 917775295785819220814545245788046907586836405547810968817197822126823566996295534365231679073763559245099161376955225385 := rfl
  have hBridge22 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0) = N3.frac (-2829431321554821093275760724166964689030462955467718999864102897859313534490374348304807709973850799492889394315939580281843566788) (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2829431321554821093275760724166964689030462955467718999864102897859313534490374348304807709973850799492889394315939580281843566788 : Int) * (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) = (-5658862643109642186551521448333929378060925910935437999728205795718627068980748696609615419947701598985778788631879160563687133576 : Int) * 1 * 501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) = N3.frac (-5658862643109642186551521448333929378060925910935437999728205795718627068980748696609615419947701598985778788631879160563687133576) (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389455932778747629428644456810298602981346173337364480719690504259031761145607635669965378759348142448597846082921757989097758791656905840883962028120749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3082891139 : Int) * (737052245677448377285781214679272609441560357784523117402675372325465423412402450424319013595574919982828000999921 : Int) * (389455932778747629428644456810298602981346173337364480719690504259031761145607635669965378759348142448597846082921757989097758791656905840883962028120749 : Int) = (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 546672922749 * 712411236357434973515892674206561469310586473174054910135686904513266288439234576957844421308144965864611210156715904764929158358286065302001 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) = N3.frac (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019) (389455932778747629428644456810298602981346173337364480719690504259031761145607635669965378759348142448597846082921757989097758791656905840883962028120749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546672922749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3082891139 : Int) * (-3082891139 : Int) * (298851284466934121717001 : Int) = (9504217774924717321 : Int) * 546672922749 * 546672922749 := rfl
  have hBridge37 : (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) = N3.frac (9504217774924717321) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P06LogY ^ 2) = (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogY) := pow_two q11EdgeS000G018082P06LogY
  have hBridge39 : (q11EdgeS000G018082P06LogY ^ 2) = N3.frac (9504217774924717321) (298851284466934121717001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298851284466934121717001 - (9504217774924717321 : Int) * 1) * (298851284466934121717001 : Int) = (298841780249159196999680 : Int) * 1 * 298851284466934121717001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2)) = N3.frac (298841780249159196999680) (298851284466934121717001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (389455932778747629428644456810298602981346173337364480719690504259031761145607635669965378759348142448597846082921757989097758791656905840883962028120749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298851284466934121717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (389443547106705201910819647663007364613100226977886639757843718223725737969332583006269574171904425955276813674493758706481147766901429947811942964920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298841780249159196999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 298851284466934121717001 * (389443547106705201910819647663007364613100226977886639757843718223725737969332583006269574171904425955276813674493758706481147766901429947811942964920320 : Int) = (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 389455932778747629428644456810298602981346173337364480719690504259031761145607635669965378759348142448597846082921757989097758791656905840883962028120749 * (298841780249159196999680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))) = N3.frac (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019) (389443547106705201910819647663007364613100226977886639757843718223725737969332583006269574171904425955276813674493758706481147766901429947811942964920320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (389443547106705201910819647663007364613100226977886639757843718223725737969332583006269574171904425955276813674493758706481147766901429947811942964920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * (194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 : Int) = (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 1 * 389443547106705201910819647663007364613100226977886639757843718223725737969332583006269574171904425955276813674493758706481147766901429947811942964920320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2)))) = N3.frac (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019) (194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G018082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G018082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G018082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087180063221 : Int) * 274877906944 - (271795015805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087180063220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271795015805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1087180063220 : Int) = (1 : Int) * 1099511627776 * (271795015805 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) / q11EdgeS000G018082P06LogDown) = N3.frac (1) (1087180063220) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5658862643109642186551521448333929378060925910935437999728205795718627068980748696609615419947701598985778788631879160563687133576 : Int) * 194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 - (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365) * (14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320 : Int) = (-169110458645234787828083392719062960205735601643845372518169170681478903392010937110822517243808466065434192932408923135595856422345450437132700335127031 : Int) * 501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 * 194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) = N3.frac (-169110458645234787828083392719062960205735601643845372518169170681478903392010937110822517243808466065434192932408923135595856422345450437132700335127031) (14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-169110458645234787828083392719062960205735601643845372518169170681478903392010937110822517243808466065434192932408923135595856422345450437132700335127031 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320) * (1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000 : Int) = (975002752583449179409775641384617878468404238996081441361768847125168264650578747097109233171200028067950155647552695781760859820598795641454452098073545454524784176569 : Int) * 14993576563608150273566556435025783537604358738648635630676983151613440911819304445741378605618320399278157326468009710199524189025705052990759804149432320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogK : Rat) * L2.lo)) = N3.frac (975002752583449179409775641384617878468404238996081441361768847125168264650578747097109233171200028067950155647552695781760859820598795641454452098073545454524784176569) (1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5658862643109642186551521448333929378060925910935437999728205795718627068980748696609615419947701598985778788631879160563687133576 : Int) * 194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 + (2272251837179056654464263777427386254612794165347575989981364600235703177888978657115019877123018450425694476443739590600019 : Int) * 501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365) * (999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488 : Int) = (-11274030576348985855205559491275745152010725123756583386290112498073906795232282310246157920500678444702098649113057470576734337119233404319786892181607 : Int) * 501722903374061776150029266006254184738806960339339300782258832918188062721318494627217972445779106095887378604268928395725988783365 * 194721773553352600955409823831503682306550113488943319878921859111862868984666291503134787085952212977638406837246879353240573883450714973905971482460160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) = N3.frac (-11274030576348985855205559491275745152010725123756583386290112498073906795232282310246157920500678444702098649113057470576734337119233404319786892181607) (999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087180063220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11274030576348985855205559491275745152010725123756583386290112498073906795232282310246157920500678444702098649113057470576734337119233404319786892181607 : Int) * 1087180063220 + (1 : Int) * 999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488) * (4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440 : Int) = (-56370152877147844557850168905449555654582166941628104778459348924273941646794486808904048916799172696858652405198459552980727315572468103195061386068483 : Int) * 999571770907210018237770429001718902506957249243242375378465543440896060787953629716091907041221359951877155097867314013301612601713670199383986943295488 * 1087180063220 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) / q11EdgeS000G018082P06LogDown)) = N3.frac (-56370152877147844557850168905449555654582166941628104778459348924273941646794486808904048916799172696858652405198459552980727315572468103195061386068483) (4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56370152877147844557850168905449555654582166941628104778459348924273941646794486808904048916799172696858652405198459552980727315572468103195061386068483 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440) * (476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000 : Int) = (325000917528254805299675480269479535701891901981021174630927301695458415248386289691820396557568634628753300934006818777608508595610875550050241978894645278874351524717 : Int) * 4997858854536050091188852145008594512534786246216211876892327717204480303939768148580459535206106799759385775489336570066508063008568350996919934716477440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) / q11EdgeS000G018082P06LogDown)) + ((q11EdgeS000G018082P06LogK : Rat) * L2.hi)) = N3.frac (325000917528254805299675480269479535701891901981021174630927301695458415248386289691820396557568634628753300934006818777608508595610875550050241978894645278874351524717) (476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749722146504 : Int) * 1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000 ≤ (975002752583449179409775641384617878468404238996081441361768847125168264650578747097109233171200028067950155647552695781760859820598795641454452098073545454524784176569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277074818511330342010169488980293867887291463317190130747451492572734054047187328477075526391878771038254863222728535580944168855135708032624753140071234514468988780544 rfl
  have hInt115 : (975002752583449179409775641384617878468404238996081441361768847125168264650578747097109233171200028067950155647552695781760859820598795641454452098073545454524784176569 : Int) * 1099511627776 < ((749722146504 : Int)+1) * 1429898887978377368313460963728502610931812166085113108699510874902099696332865185331476078569252052238288624426651927013351839926310067462039928832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152824069467047026303291474748208743044520702767922977952059382329365642285677856854400552177373281200033761203923391432407671071174359429415175691928765485531011219455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogK : Rat) * L2.lo))) = N3.frac (749722146504) 1099511627776 := root129_rdn_cert (749722146504 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749722146506 : Int)-1) * 476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000 < (325000917528254805299675480269479535701891901981021174630927301695458415248386289691820396557568634628753300934006818777608508595610875550050241978894645278874351524717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97764581246496991630373592809506714343709983870872794428688087542427495128238423316890388013630945858599251070195418313019904513656566815646357065251709918016167739391 rfl
  have hInt119 : (325000917528254805299675480269479535701891901981021174630927301695458415248386289691820396557568634628753300934006818777608508595610875550050241978894645278874351524717 : Int) * 1099511627776 ≤ (749722146506 : Int) * 476632962659459122771153654576167536977270722028371036233170291634033232110955061777158692856417350746096208142217309004450613308770022487346642944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378868381412962131140780061766660822633560738157498241804482204091605736982716638460268304842786404887496957072021890691430708795113455671700285878748290081983832260608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) / q11EdgeS000G018082P06LogDown)) + ((q11EdgeS000G018082P06LogK : Rat) * L2.hi))) = N3.frac (749722146506) 1099511627776 := root129_rup_cert (749722146506 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P06LogPositive.lo = N3.frac (93715268313) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G018082P06LogPositive.hi = N3.frac (374861073253) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749722146504 : Int) * 137438953472 = (93715268313 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogK : Rat) * L2.lo))) = q11EdgeS000G018082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749722146506 : Int) * 549755813888 = (374861073253 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P06LogY * q11EdgeS000G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P06LogY) * q11EdgeS000G018082P06LogP6) / ((1 : Rat) - (q11EdgeS000G018082P06LogY ^ 2))))) + ((q11EdgeS000G018082P06LogUp - q11EdgeS000G018082P06LogDown) / q11EdgeS000G018082P06LogDown)) + ((q11EdgeS000G018082P06LogK : Rat) * L2.hi))) = q11EdgeS000G018082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P06LogValue : QI := ⟨((93715268313 : Rat) / 137438953472), ((374861073253 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P06LogValue_exact : logI q11EdgeS000G018082P06LogArgument = q11EdgeS000G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P06LogArgument q11EdgeS000G018082P06LogK q11EdgeS000G018082P06LogPositive q11EdgeS000G018082P06LogValue q11EdgeS000G018082P06LogK_exact q11EdgeS000G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06LogArgument = N3.frac (126615393085818696291432415016465711041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (126615393085818696291432415016465711041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126615393085818696291432415016465711040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P06LogPositive.lo = N3.frac (93715268313) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G018082P06LogPositive.hi = N3.frac (374861073253) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G018082P06LogValue.lo = N3.frac (93715268313) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G018082P06LogValue.hi = N3.frac (374861073253) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93715268313 : Int) * 137438953472 = (93715268313 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G018082P06LogPositive.lo = q11EdgeS000G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374861073253 : Int) * 549755813888 = (374861073253 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G018082P06LogPositive.hi = q11EdgeS000G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P06AtanMagnitude : Rat := ((11249347129895656929 : Rat) / 259965838000000000)
def q11EdgeS000G018082P06AtanReduced : Rat := ((259965838000000000 : Rat) / 11249347129895656929)
def q11EdgeS000G018082P06AtanRatio : Rat := ((259965838000000000 : Rat) / 11249347129895656929)
def q11EdgeS000G018082P06AtanDown : Rat := ((12704535579 : Rat) / 549755813888)
def q11EdgeS000G018082P06AtanUp : Rat := ((25409071159 : Rat) / 1099511627776)
def q11EdgeS000G018082P06AtanIndex : Nat := 0
theorem q11EdgeS000G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P06AtanArgument = q11EdgeS000G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P06AtanArgument = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (11249347129895656929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11249347129895656929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P06AtanMagnitude = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11249347129895656929 : Int) * 259965838000000000 = (11249347129895656929 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P06AtanArgument = q11EdgeS000G018082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P06AtanMagnitude = q11EdgeS000G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P06AtanMagnitude = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (11249347129895656929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10989381291895656928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (11249347129895656929 : Int) = (259965838000000000 : Int) * 1 * (11249347129895656929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P06AtanMagnitude) = N3.frac (259965838000000000) (11249347129895656929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P06AtanReduced = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hInt14 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 11249347129895656929 = (259965838000000000 : Int) * 11249347129895656929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P06AtanMagnitude) = q11EdgeS000G018082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P06AtanIndex_exact : atIdx q11EdgeS000G018082P06AtanReduced = q11EdgeS000G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P06AtanReduced = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11249347129895656929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11249347129895656928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 11249347129895656929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9169620425895656928 rfl
  have hBridge13 : q11EdgeS000G018082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P06AtanIndex]
theorem q11EdgeS000G018082P06AtanRatio_exact : (q11EdgeS000G018082P06AtanReduced - (q11EdgeS000G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P06AtanReduced * ((q11EdgeS000G018082P06AtanIndex : Rat) / 4)) = q11EdgeS000G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P06AtanReduced = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 11249347129895656929) * (11249347129895656929 : Int) = (259965838000000000 : Int) * 11249347129895656929 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P06AtanReduced - ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (11249347129895656929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11249347129895656929 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P06AtanReduced * ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P06AtanReduced * ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (11249347129895656929 : Int) = (259965838000000000 : Int) * 11249347129895656929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P06AtanReduced - ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P06AtanReduced * ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (11249347129895656929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P06AtanRatio = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hInt35 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11249347129895656929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 11249347129895656929 = (259965838000000000 : Int) * 11249347129895656929 := rfl
  have hBridge38 : ((q11EdgeS000G018082P06AtanReduced - ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P06AtanReduced * ((q11EdgeS000G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P06AtanDown_exact : rdn q11EdgeS000G018082P06AtanRatio = q11EdgeS000G018082P06AtanDown := by
  have hBridge1 : q11EdgeS000G018082P06AtanRatio = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hInt2 : 0 < (11249347129895656929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25409071158 : Int) * 11249347129895656929 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 970100263883246218 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((25409071158 : Int)+1) * 11249347129895656929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10279246866012410710 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P06AtanRatio) = N3.frac (25409071158) 1099511627776 := root129_rdn_cert (25409071158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25409071158 : Int) * 549755813888 = (12704535579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P06AtanRatio) = q11EdgeS000G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P06AtanUp_exact : rup q11EdgeS000G018082P06AtanRatio = q11EdgeS000G018082P06AtanUp := by
  have hBridge1 : q11EdgeS000G018082P06AtanRatio = N3.frac (259965838000000000) (11249347129895656929) := rfl
  have hInt2 : 0 < (11249347129895656929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25409071159 : Int)-1) * 11249347129895656929 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 970100263883246217 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (25409071159 : Int) * 11249347129895656929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10279246866012410711 rfl
  have hBridge5 : (rup q11EdgeS000G018082P06AtanRatio) = N3.frac (25409071159) 1099511627776 := root129_rup_cert (25409071159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P06AtanUp = N3.frac (25409071159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25409071159 : Int) * 1099511627776 = (25409071159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P06AtanRatio) = q11EdgeS000G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P06AtanH0 : Rat := ((970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G018082P06AtanH1 : Rat := ((3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G018082P06AtanH2 : Rat := ((2124927325857114967384295533597159755939739407900273988827908929180478213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G018082P06AtanH3 : Rat := ((1004365203176107248334802573345807358761876345751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G018082P06AtanH4 : Rat := ((3323093356921727538654815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P06AtanP1 : Rat := ((161405224278076865241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082P06AtanP2 : Rat := ((26051646424256293524209580950261273988081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082P06AtanP3 : Rat := ((4204871833920246261708893684200822399518472145668578877192521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082P06AtanP4 : Rat := ((678688281414465724323003460349377047771204589981670045576220873410747750530062561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082P06AtanP5 : Rat := ((109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082P06AtanP6 : Rat := ((17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082P06AtanH6_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 6 0 = q11EdgeS000G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P06AtanH5_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 5 1 = q11EdgeS000G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-161405224278076865241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH6)) = q11EdgeS000G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 5 0 q11EdgeS000G018082P06AtanH6 q11EdgeS000G018082P06AtanH5 q11EdgeS000G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9921337c956fd4af : q11EdgeS000G018082P06AtanH4 = N3.frac (3323093356921727538654815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanH4_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 4 2 = q11EdgeS000G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH4 = N3.frac (3323093356921727538654815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9921337c956fd4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-161405224278076865241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-161405224278076865241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH5) = N3.frac (-161405224278076865241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-161405224278076865241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323093356921727538654815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH5)) = N3.frac (3323093356921727538654815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323093356921727538654815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323093356921727538654815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH5)) = q11EdgeS000G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 4 1 q11EdgeS000G018082P06AtanH5 q11EdgeS000G018082P06AtanH4 q11EdgeS000G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6221808111f8afa : q11EdgeS000G018082P06AtanH3 = N3.frac (1004365203176107248334802573345807358761876345751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanH3_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 3 3 = q11EdgeS000G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH3 = N3.frac (1004365203176107248334802573345807358761876345751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6221808111f8afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH4 = N3.frac (3323093356921727538654815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9921337c956fd4af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-161405224278076865241 : Int) * (3323093356921727538654815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-59596069841215418604392735233888178796753935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH4) = N3.frac (-59596069841215418604392735233888178796753935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-59596069841215418604392735233888178796753935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004365203176107248334802573345807358761876345751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH4)) = N3.frac (1004365203176107248334802573345807358761876345751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004365203176107248334802573345807358761876345751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004365203176107248334802573345807358761876345751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH4)) = q11EdgeS000G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 3 2 q11EdgeS000G018082P06AtanH4 q11EdgeS000G018082P06AtanH3 q11EdgeS000G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88bf45b9178d958c : q11EdgeS000G018082P06AtanH2 = N3.frac (2124927325857114967384295533597159755939739407900273988827908929180478213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanH2_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 2 4 = q11EdgeS000G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH2 = N3.frac (2124927325857114967384295533597159755939739407900273988827908929180478213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88bf45b9178d958c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH3 = N3.frac (1004365203176107248334802573345807358761876345751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6221808111f8afa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-161405224278076865241 : Int) * (1004365203176107248334802573345807358761876345751 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-162109790875735829121854396832816683040431105641014032429706349940991 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH3) = N3.frac (-162109790875735829121854396832816683040431105641014032429706349940991) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-162109790875735829121854396832816683040431105641014032429706349940991 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124927325857114967384295533597159755939739407900273988827908929180478213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH3)) = N3.frac (2124927325857114967384295533597159755939739407900273988827908929180478213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124927325857114967384295533597159755939739407900273988827908929180478213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124927325857114967384295533597159755939739407900273988827908929180478213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH3)) = q11EdgeS000G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 2 3 q11EdgeS000G018082P06AtanH3 q11EdgeS000G018082P06AtanH2 q11EdgeS000G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f00180cbf1143a0f : q11EdgeS000G018082P06AtanH1 = N3.frac (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanH1_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 1 5 = q11EdgeS000G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH1 = N3.frac (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f00180cbf1143a0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH2 = N3.frac (2124927325857114967384295533597159755939739407900273988827908929180478213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88bf45b9178d958c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-161405224278076865241 : Int) * (2124927325857114967384295533597159755939739407900273988827908929180478213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-342974371604581762943702368288815955527054551066574457475483758924251193235925164604337494333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH2) = N3.frac (-342974371604581762943702368288815955527054551066574457475483758924251193235925164604337494333) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-342974371604581762943702368288815955527054551066574457475483758924251193235925164604337494333 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH2)) = N3.frac (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH2)) = q11EdgeS000G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 1 4 q11EdgeS000G018082P06AtanH2 q11EdgeS000G018082P06AtanH1 q11EdgeS000G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_940684142753ddbc : q11EdgeS000G018082P06AtanH0 = N3.frac (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanH0_exact : hsum (-q11EdgeS000G018082P06AtanDown ^ 2) 0 6 = q11EdgeS000G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge8 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (-161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P06AtanH0 = N3.frac (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_940684142753ddbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P06AtanH1 = N3.frac (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f00180cbf1143a0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-161405224278076865241 : Int) * (3211295330125617433313057005689186536985142434422235106430741591737112380895083676689157313573961 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-172773280994022056242197651577782561505551364758651694363380079495135265018906379991797287030251009034939977694529867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH1) = N3.frac (-172773280994022056242197651577782561505551364758651694363380079495135265018906379991797287030251009034939977694529867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-172773280994022056242197651577782561505551364758651694363380079495135265018906379991797287030251009034939977694529867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH1)) = N3.frac (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P06AtanDown ^ 2)) * q11EdgeS000G018082P06AtanH1)) = q11EdgeS000G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P06AtanDown ^ 2) 0 5 q11EdgeS000G018082P06AtanH1 q11EdgeS000G018082P06AtanH0 q11EdgeS000G018082P06AtanH1_exact hBridge33
theorem q11EdgeS000G018082P06AtanP0_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6993a5e364496090 : q11EdgeS000G018082P06AtanP1 = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP1_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP1 = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6993a5e364496090
  have hBridge2 : q11EdgeS000G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP0 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161405224278076865241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (161405224278076865241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP0 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 0 q11EdgeS000G018082P06AtanP0 q11EdgeS000G018082P06AtanP1 q11EdgeS000G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82ef6bb6d1569ade : q11EdgeS000G018082P06AtanP2 = N3.frac (26051646424256293524209580950261273988081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP2_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP2 = N3.frac (26051646424256293524209580950261273988081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82ef6bb6d1569ade
  have hBridge2 : q11EdgeS000G018082P06AtanP1 = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6993a5e364496090
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161405224278076865241 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (26051646424256293524209580950261273988081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP1 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (26051646424256293524209580950261273988081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26051646424256293524209580950261273988081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (26051646424256293524209580950261273988081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP1 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 1 q11EdgeS000G018082P06AtanP1 q11EdgeS000G018082P06AtanP2 q11EdgeS000G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f15a03e0826e02c1 : q11EdgeS000G018082P06AtanP3 = N3.frac (4204871833920246261708893684200822399518472145668578877192521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP3_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP3 = N3.frac (4204871833920246261708893684200822399518472145668578877192521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f15a03e0826e02c1
  have hBridge2 : q11EdgeS000G018082P06AtanP2 = N3.frac (26051646424256293524209580950261273988081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82ef6bb6d1569ade
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26051646424256293524209580950261273988081 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4204871833920246261708893684200822399518472145668578877192521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP2 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (4204871833920246261708893684200822399518472145668578877192521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4204871833920246261708893684200822399518472145668578877192521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4204871833920246261708893684200822399518472145668578877192521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP2 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 2 q11EdgeS000G018082P06AtanP2 q11EdgeS000G018082P06AtanP3 q11EdgeS000G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d57a4b8f4639ef14 : q11EdgeS000G018082P06AtanP4 = N3.frac (678688281414465724323003460349377047771204589981670045576220873410747750530062561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP4_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP4 = N3.frac (678688281414465724323003460349377047771204589981670045576220873410747750530062561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d57a4b8f4639ef14
  have hBridge2 : q11EdgeS000G018082P06AtanP3 = N3.frac (4204871833920246261708893684200822399518472145668578877192521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f15a03e0826e02c1
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4204871833920246261708893684200822399518472145668578877192521 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (678688281414465724323003460349377047771204589981670045576220873410747750530062561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP3 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (678688281414465724323003460349377047771204589981670045576220873410747750530062561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (678688281414465724323003460349377047771204589981670045576220873410747750530062561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (678688281414465724323003460349377047771204589981670045576220873410747750530062561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP3 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 3 q11EdgeS000G018082P06AtanP3 q11EdgeS000G018082P06AtanP4 q11EdgeS000G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29fe16a65297afe0 : q11EdgeS000G018082P06AtanP5 = N3.frac (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP5_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP5 = N3.frac (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29fe16a65297afe0
  have hBridge2 : q11EdgeS000G018082P06AtanP4 = N3.frac (678688281414465724323003460349377047771204589981670045576220873410747750530062561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d57a4b8f4639ef14
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (678688281414465724323003460349377047771204589981670045576220873410747750530062561 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP4 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP4 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 4 q11EdgeS000G018082P06AtanP4 q11EdgeS000G018082P06AtanP5 q11EdgeS000G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c0f2656c4feea35 : q11EdgeS000G018082P06AtanP6 = N3.frac (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanP6_exact : (q11EdgeS000G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P06AtanP6 = N3.frac (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c0f2656c4feea35
  have hBridge2 : q11EdgeS000G018082P06AtanP5 = N3.frac (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29fe16a65297afe0
  have hBridge3 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12704535579 : Int) * (12704535579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (161405224278076865241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P06AtanDown ^ 2) = (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanDown) := pow_two q11EdgeS000G018082P06AtanDown
  have hBridge10 : (q11EdgeS000G018082P06AtanDown ^ 2) = N3.frac (161405224278076865241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109543834276604386846212891961047609855920385687191287768893659070162484691292688657410757094496342201 : Int) * (161405224278076865241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P06AtanP5 * (q11EdgeS000G018082P06AtanDown ^ 2)) = N3.frac (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P06AtanP5 * (q11EdgeS000G018082P06AtanDown ^ 2)) = q11EdgeS000G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P06AtanDown ^ 2) 5 q11EdgeS000G018082P06AtanP5 q11EdgeS000G018082P06AtanP6 q11EdgeS000G018082P06AtanP5_exact hBridge19
def q11EdgeS000G018082P06AtanSeries : QI := ⟨((48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Rat) / (5005 * 2 ^ 507)), ((48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082P06AtanShifted : QI := ⟨((48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Rat) / (5005 * 2 ^ 507)), ((48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G018082P06AtanPositive : QI := ⟨((61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Rat) / (95462799072265625 * 2 ^ 507)), ((61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G018082P06AtanValue : QI := ⟨((1701704276767 : Rat) / 1099511627776), ((1701704276769 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec1719b0fbad53a4 : q11EdgeS000G018082P06AtanSeries.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6242d3e643e6565f : q11EdgeS000G018082P06AtanSeries.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanSeries_exact : atser q11EdgeS000G018082P06AtanRatio = q11EdgeS000G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P06AtanRatio q11EdgeS000G018082P06AtanDown q11EdgeS000G018082P06AtanUp q11EdgeS000G018082P06AtanH0 q11EdgeS000G018082P06AtanP6 q11EdgeS000G018082P06AtanSeries
    q11EdgeS000G018082P06AtanDown_exact q11EdgeS000G018082P06AtanUp_exact q11EdgeS000G018082P06AtanH0_exact q11EdgeS000G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06AtanDown = N3.frac (12704535579) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P06AtanUp = N3.frac (25409071159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P06AtanH0 = N3.frac (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_940684142753ddbc
  have hBridge7 : q11EdgeS000G018082P06AtanP6 = N3.frac (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c0f2656c4feea35
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12704535579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12704535579 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12704535579 : Int) * (970692659398165945734313350415960861595659224259509954203882569401119449184672363085255723233334070380440373703465416373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (12332199427598127984927767241494269215613547326564484142287886722894458764595552578274637546131269615941194793403732377906827634967 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) = N3.frac (12332199427598127984927767241494269215613547326564484142287886722894458764595552578274637546131269615941194793403732377906827634967) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12704535579 : Int) * (17680947139695815060413400178764464092508566005097420249948578183099101142907637881785964978722151596683102076994898335441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) = N3.frac (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat)) = N3.frac (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12332199427598127984927767241494269215613547326564484142287886722894458764595552578274637546131269615941194793403732377906827634967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) - ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat))) = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12332199427598127984927767241494269215613547326564484142287886722894458764595552578274637546131269615941194793403732377906827634967 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (224628222006683765672426077019478094324143024174030070926586784447645706952989648979997988135023552915492128725270483304098061155339 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (48453321477145414809098742815827685770344948292835573323364843047365968999273613392252296227795815283574342078688543728817018085239709213542163830972288139 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) + ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat))) = N3.frac (48453321477145414809098742815827685770344948292835573323364843047365968999273613392252296227795815283574342078688543728817018085239709213542163830972288139) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25409071159 : Int) * 549755813888 - (12704535579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082P06AtanUp - q11EdgeS000G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((48453321477145414809098742815827685770344948292835573323364843047365968999273613392252296227795815283574342078688543728817018085239709213542163830972288139 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) + ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P06AtanUp - q11EdgeS000G018082P06AtanDown)) = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P06AtanSeries.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec1719b0fbad53a4
  have hBridge52 : q11EdgeS000G018082P06AtanSeries.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6242d3e643e6565f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) - ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat))) = q11EdgeS000G018082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanH0) + ((q11EdgeS000G018082P06AtanDown * q11EdgeS000G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P06AtanUp - q11EdgeS000G018082P06AtanDown)) = q11EdgeS000G018082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a50ffa9f6f397c37 : q11EdgeS000G018082P06AtanShifted.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5b7c44582e047fb : q11EdgeS000G018082P06AtanShifted.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanShifted_exact : atanS q11EdgeS000G018082P06AtanReduced = q11EdgeS000G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P06AtanReduced q11EdgeS000G018082P06AtanRatio q11EdgeS000G018082P06AtanIndex q11EdgeS000G018082P06AtanSeries q11EdgeS000G018082P06AtanShifted
    q11EdgeS000G018082P06AtanIndex_exact q11EdgeS000G018082P06AtanRatio_exact q11EdgeS000G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06AtanSeries.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec1719b0fbad53a4
  have hBridge5 : q11EdgeS000G018082P06AtanSeries.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6242d3e643e6565f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P06AtanSeries.lo) = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P06AtanSeries.hi) = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P06AtanShifted.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a50ffa9f6f397c37
  have hBridge17 : q11EdgeS000G018082P06AtanShifted.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5b7c44582e047fb
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P06AtanSeries.lo) = q11EdgeS000G018082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P06AtanSeries.hi) = q11EdgeS000G018082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_857bf603da4783a7 : q11EdgeS000G018082P06AtanPositive.lo = N3.frac (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18105153fb241181 : q11EdgeS000G018082P06AtanPositive.hi = N3.frac (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P06AtanPositive_exact : atanP q11EdgeS000G018082P06AtanMagnitude = q11EdgeS000G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P06AtanMagnitude q11EdgeS000G018082P06AtanReduced q11EdgeS000G018082P06AtanShifted q11EdgeS000G018082P06AtanPositive
    q11EdgeS000G018082P06AtanReduced_exact q11EdgeS000G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06AtanMagnitude = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (11249347129895656929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10989381291895656928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P06AtanShifted.lo = N3.frac (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a50ffa9f6f397c37
  have hBridge24 : q11EdgeS000G018082P06AtanShifted.hi = N3.frac (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5b7c44582e047fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (48453321479052684278621636018716466792697828829978118941533566266366222976681448542739714065772149761825413528353452638761188025131276244581572750400752779 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P06AtanShifted.hi) = N3.frac (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (48453321477145414808925779084882539270777180213530575190735252918751965844660141568227609033442013253859743627824575593072089146121250941398008323882677109 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P06AtanShifted.lo) = N3.frac (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P06AtanPositive.lo = N3.frac (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_857bf603da4783a7
  have hBridge46 : q11EdgeS000G018082P06AtanPositive.hi = N3.frac (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18105153fb241181
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P06AtanShifted.hi) = q11EdgeS000G018082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P06AtanShifted.lo) = q11EdgeS000G018082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P06AtanValue_exact : atanI q11EdgeS000G018082P06AtanArgument = q11EdgeS000G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P06AtanArgument q11EdgeS000G018082P06AtanMagnitude q11EdgeS000G018082P06AtanPositive q11EdgeS000G018082P06AtanValue
    q11EdgeS000G018082P06AtanMagnitude_exact q11EdgeS000G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06AtanArgument = N3.frac (11249347129895656929) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (11249347129895656929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11249347129895656929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P06AtanPositive.lo = N3.frac (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_857bf603da4783a7
  have hBridge10 : q11EdgeS000G018082P06AtanPositive.hi = N3.frac (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18105153fb241181
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1701704276767 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22950706073841904078630933535744519460016358086499147632674809535802202344345765060015779171324402889784784513294275584095097266312295164728069639747251749133473697234944 rfl
  have hInt13 : (61905071510988790537214925807315533582338531371992032630968219506462211504123020338385599319593443260291454771936354927690808409716872312587862382208549400949818711295969 : Int) * 1099511627776 < ((1701704276767 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17047633751646841183615195450149361782279280195838594729053396756485760670804127877461678866007507038291845989778083193739698556471289777244365127305548250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P06AtanPositive.lo) = N3.frac (1701704276767) 1099511627776 := root129_rdn_cert (1701704276767 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1701704276769 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22950706297362415070725382644660205486697900060477801140896307846565172495947292300744144175114529003715221856464523175888542134393986784374912682217223023354471207927807 rfl
  have hInt17 : (61905071511025168815569211652672414707978387669548446459916787109563930449925598041571589477845655594774940197127608842368901730670383087632118385448864948149610084349983 : Int) * 1099511627776 ≤ (1701704276769 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17047633528126330191520746341233675755597738221859941220831898445722790519202600636733313862217380924361408646607835601946253688389598157597522084835576976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G018082P06AtanPositive.hi) = N3.frac (1701704276769) 1099511627776 := root129_rup_cert (1701704276769 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P06AtanValue.lo = N3.frac (1701704276767) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082P06AtanValue.hi = N3.frac (1701704276769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701704276767 : Int) * 1099511627776 = (1701704276767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P06AtanPositive.lo) = q11EdgeS000G018082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701704276769 : Int) * 1099511627776 = (1701704276769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P06AtanPositive.hi) = q11EdgeS000G018082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P06 : EV := ⟨⟨((-60218035647 : Rat) / 68719476736), ((-963488570349 : Rat) / 1099511627776)⟩, ⟨((93715268313 : Rat) / 274877906944), ((374861073253 : Rat) / 1099511627776)⟩, ⟨((1701704276767 : Rat) / 1099511627776), ((1701704276769 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082P06AtU_exact : edge q11EdgeS000G018082P06U q11EdgeS000G018082Y = q11EdgeS000G018082P06 := by
  refine q11Edge082_exact q11EdgeS000G018082P06U q11EdgeS000G018082Y q11EdgeS000G018082P06LogArgument q11EdgeS000G018082P06AtanArgument q11EdgeS000G018082P06LogValue q11EdgeS000G018082P06AtanValue q11EdgeS000G018082P06
    q11EdgeS000G018082P06LogArgument_exact q11EdgeS000G018082P06AtanArgument_exact q11EdgeS000G018082P06LogValue_exact q11EdgeS000G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P06U = N3.frac (11249347129895656929) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (11249347129895656929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11249347129895656929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P06LogValue.lo = N3.frac (93715268313) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G018082P06LogValue.hi = N3.frac (374861073253) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93715268313 : Int) * (274877906944 : Int) = (93715268313 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) = N3.frac (93715268313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374861073253 : Int) * (1099511627776 : Int) = (374861073253 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) = N3.frac (374861073253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P06AtanValue.lo = N3.frac (1701704276767) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082P06AtanValue.hi = N3.frac (1701704276769) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93715268313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181162638631 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-181162638631) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (169189696881614657935114240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11249347129895656929 : Int) * (-181162638631 : Int) * (169189696881614657935114240000 : Int) = (-156766262225227993304982940323 : Int) * 8001610911236605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (-156766262225227993304982940323) (169189696881614657935114240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1701704276767 : Int) * (13746662871631190957228032 : Int) = (691226528652995446478125 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.lo) = N3.frac (691226528652995446478125) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (169189696881614657935114240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-156766262225227993304982940323 : Int) * 13746662871631190957228032 + (691226528652995446478125 : Int) * 169189696881614657935114240000) * (2199466059460990553156485120000 : Int) = (-1927365164343484641528278224199 : Int) * 169189696881614657935114240000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.lo)) = N3.frac (-1927365164343484641528278224199) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374861073253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724650554523 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-724650554523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11249347129895656929 : Int) * (-724650554523 : Int) * (8797864237843962212625940480000 : Int) = (-8151845635700606304729217239867 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (-8151845635700606304729217239867) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1701704276769 : Int) * (13746662871631190957228032 : Int) = (691226528653807839721875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.hi) = N3.frac (691226528653807839721875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8151845635700606304729217239867 : Int) * 13746662871631190957228032 + (691226528653807839721875 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-7709460657362169287307217239867 : Int) * 8797864237843962212625940480000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.hi)) = N3.frac (-7709460657362169287307217239867) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199466059460990553156485120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-963488570352 : Int) * 2199466059460990553156485120000 ≤ (-1927365164343484641528278224199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754259187706470582503998488576 rfl
  have hInt80 : (-1927365164343484641528278224199 : Int) * 1099511627776 < ((-963488570352 : Int)+1) * 2199466059460990553156485120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445206871754519970652486631423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.lo))) = N3.frac (-963488570352) 1099511627776 := root129_rdn_cert (-963488570352 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-963488570349 : Int)-1) * 8797864237843962212625940480000 < (-7709460657362169287307217239867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2361767172757869200377756254207 rfl
  have hInt84 : (-7709460657362169287307217239867 : Int) * 1099511627776 ≤ (-963488570349 : Int) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6436097065086093012248184225792 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.hi))) = N3.frac (-963488570349) 1099511627776 := root129_rup_cert (-963488570349 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P06.g.lo = N3.frac (-60218035647) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-963488570352 : Int) * 68719476736 = (-60218035647 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.lo))) = q11EdgeS000G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P06.g.hi = N3.frac (-963488570349) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-963488570349 : Int) * 1099511627776 = (-963488570349 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P06AtanValue.hi))) = q11EdgeS000G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P06.l.lo = N3.frac (93715268313) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93715268313 : Int) * 274877906944 = (93715268313 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.lo) = q11EdgeS000G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P06.l.hi = N3.frac (374861073253) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374861073253 : Int) * 1099511627776 = (374861073253 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P06LogValue.hi) = q11EdgeS000G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P06.a.lo = N3.frac (1701704276767) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701704276767 : Int) * 1099511627776 = (1701704276767 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082P06AtanValue.lo = q11EdgeS000G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P06.a.hi = N3.frac (1701704276769) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701704276769 : Int) * 1099511627776 = (1701704276769 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082P06AtanValue.hi = q11EdgeS000G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P06_exact : edge (q11EdgeS000G018082X - pinnedEdge 6) q11EdgeS000G018082Y = q11EdgeS000G018082P06 := by
  rw [q11EdgeS000G018082P06U_exact]
  exact q11EdgeS000G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
