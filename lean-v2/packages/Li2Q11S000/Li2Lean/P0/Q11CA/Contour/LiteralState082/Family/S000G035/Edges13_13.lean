/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082F04U : Rat := ((345481320865853048629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082F04LogArgument : Rat := ((119367067453998039041468722380133438779641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082F04AtanArgument : Rat := ((3881812593998348861 : Rat) / 35038145000000000)
theorem q11EdgeS000G035082F04U_exact : q11EdgeS000G035082X + frequencyEdge 4 = q11EdgeS000G035082F04U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 2 + (9 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (345481320865853048629 : Int) * 50037086961665605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G035082X + frequencyEdge 4) = N3.frac (345481320865853048629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082F04U = N3.frac (345481320865853048629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (345481320865853048629 : Int) * 50037086961665605000 = (345481320865853048629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X + frequencyEdge 4) = q11EdgeS000G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082F04LogArgument_exact : q11EdgeS000G035082F04U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082F04LogArgument := by
  have hBridge1 : q11EdgeS000G035082F04U = N3.frac (345481320865853048629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (345481320865853048629 : Int) * (345481320865853048629 : Int) * (2503710071609286086054795840016025000000 : Int) = (119357343067214509082443722380133438779641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082F04U * q11EdgeS000G035082F04U) = N3.frac (119357343067214509082443722380133438779641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04U ^ 2) = (q11EdgeS000G035082F04U * q11EdgeS000G035082F04U) := pow_two q11EdgeS000G035082F04U
  have hBridge8 : (q11EdgeS000G035082F04U ^ 2) = N3.frac (119357343067214509082443722380133438779641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((119357343067214509082443722380133438779641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082F04U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082F04LogArgument = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 = (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082F04U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082F04AtanArgument_exact : q11EdgeS000G035082F04U / q11EdgeS000G035082Y = q11EdgeS000G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G035082F04U = N3.frac (345481320865853048629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (345481320865853048629 : Int) * 10007417392333121 * (35038145000000000 : Int) = (3881812593998348861 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082F04U / q11EdgeS000G035082Y) = N3.frac (3881812593998348861) (35038145000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082F04AtanArgument = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hInt10 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881812593998348861 : Int) * 35038145000000000 = (3881812593998348861 : Int) * 35038145000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082F04U / q11EdgeS000G035082Y) = q11EdgeS000G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082F04LogK : Int := 6
def q11EdgeS000G035082F04LogDown : Rat := ((819068720053 : Rat) / 1099511627776)
def q11EdgeS000G035082F04LogUp : Rat := ((409534360027 : Rat) / 549755813888)
def q11EdgeS000G035082F04LogY : Rat := ((-280442907723 : Rat) / 1918580347829)
theorem q11EdgeS000G035082F04LogK_exact : logRed q11EdgeS000G035082F04LogArgument = q11EdgeS000G035082F04LogK := by
  have hBridge1 : q11EdgeS000G035082F04LogArgument = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (523415072729012731921352148576987165961 : Int) * 119367067453998039041468722380133438779641 + (-24954375908519081166242156589786542501239 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082F04LogArgument.num = (119367067453998039041468722380133438779641 : Int) ∧ q11EdgeS000G035082F04LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (523415072729012731921352148576987165961) (-24954375908519081166242156589786542501239) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 119367067453998039041468722380133438779641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (119367067453998039041468722380133438779641 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 119367067453998039041468722380133438779641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160237444582994309507506933761025600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119367067453998039041468722380133438779641 : Int) * 1 * (160237444582994309507506933761025600000000 : Int) = (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082F04LogArgument / pow2z (6 : Int)) = N3.frac (119367067453998039041468722380133438779641) (160237444582994309507506933761025600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160237444582994309507506933761025600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160237444582994309507506933761025599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (119367067453998039041468722380133438779641 : Int) * 3 ≤ (4 : Int) * 160237444582994309507506933761025600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282848575969983120905621567903702083661077 rfl
  have hBridge42 : (q11EdgeS000G035082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160237444582994309507506933761025600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160237444582994309507506933761025599999999 rfl
  have hInt45 : (2 : Int) * 160237444582994309507506933761025600000000 ≤ (119367067453998039041468722380133438779641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37626313196005498109392299618349116338923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 119367067453998039041468722380133438779641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G035082F04LogDown_exact : rdn (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK) = q11EdgeS000G035082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogArgument = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160237444582994309507506933761025600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119367067453998039041468722380133438779641 : Int) * 1 * (160237444582994309507506933761025600000000 : Int) = (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK) = N3.frac (119367067453998039041468722380133438779641) (160237444582994309507506933761025600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160237444582994309507506933761025600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819068720053 : Int) * 160237444582994309507506933761025600000000 ≤ (119367067453998039041468722380133438779641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36308487101040679305666748125162078908416 rfl
  have hInt18 : (119367067453998039041468722380133438779641 : Int) * 1099511627776 < ((819068720053 : Int)+1) * 160237444582994309507506933761025600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123928957481953630201840185635863521091583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK)) = N3.frac (819068720053) 1099511627776 := root129_rdn_cert (819068720053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F04LogDown = N3.frac (819068720053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819068720053 : Int) * 1099511627776 = (819068720053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK)) = q11EdgeS000G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F04LogUp_exact : rup (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK) = q11EdgeS000G035082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogArgument = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160237444582994309507506933761025600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119367067453998039041468722380133438779641 : Int) * 1 * (160237444582994309507506933761025600000000 : Int) = (119367067453998039041468722380133438779641 : Int) * 2503710071609286086054795840016025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK) = N3.frac (119367067453998039041468722380133438779641) (160237444582994309507506933761025600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160237444582994309507506933761025600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819068720054 : Int)-1) * 160237444582994309507506933761025600000000 < (119367067453998039041468722380133438779641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36308487101040679305666748125162078908415 rfl
  have hInt18 : (119367067453998039041468722380133438779641 : Int) * 1099511627776 ≤ (819068720054 : Int) * 160237444582994309507506933761025600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123928957481953630201840185635863521091584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK)) = N3.frac (819068720054) 1099511627776 := root129_rup_cert (819068720054 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F04LogUp = N3.frac (409534360027) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819068720054 : Int) * 549755813888 = (409534360027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082F04LogArgument / pow2z q11EdgeS000G035082F04LogK)) = q11EdgeS000G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F04LogY_exact : logCoordinate q11EdgeS000G035082F04LogDown = q11EdgeS000G035082F04LogY := by
  have hBridge1 : q11EdgeS000G035082F04LogDown = N3.frac (819068720053) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819068720053 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280442907723 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082F04LogDown - (1 : Rat)) = N3.frac (-280442907723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819068720053 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918580347829 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082F04LogDown + (1 : Rat)) = N3.frac (1918580347829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280442907723 : Int) * 1099511627776 * (1918580347829 : Int) = (-280442907723 : Int) * 1099511627776 * (1918580347829 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082F04LogDown - (1 : Rat)) / (q11EdgeS000G035082F04LogDown + (1 : Rat))) = N3.frac (-280442907723) (1918580347829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082F04LogDown = ((q11EdgeS000G035082F04LogDown - (1 : Rat)) / (q11EdgeS000G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082F04LogDown = N3.frac (-280442907723) (1918580347829) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt23 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280442907723 : Int) * 1918580347829 = (-280442907723 : Int) * 1918580347829 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082F04LogDown = q11EdgeS000G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082F04LogH0 : Rat := ((23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692 : Rat) / 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035)
def q11EdgeS000G035082F04LogH1 : Rat := ((6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299 : Rat) / 19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905)
def q11EdgeS000G035082F04LogH2 : Rat := ((354540894260670024361030695618716959101301393340399907403895366381694256672 : Rat) / 1745613107163873286701296532977835938207846131312602998417521638296940478235)
def q11EdgeS000G035082F04LogH3 : Rat := ((13778500056126443631020977985240098911443293958645 : Rat) / 94845778716248746011372974660572331292463977268567)
def q11EdgeS000G035082F04LogH4 : Rat := ((3745299098387390246595292 : Rat) / 33128554959680819625119169)
def q11EdgeS000G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F04LogP1 : Rat := ((78648224492131093044729 : Rat) / 3680950551075646625013241)
def q11EdgeS000G035082F04LogP2 : Rat := ((6185543215764649128486389563991712319594683441 : Rat) / 13549396959464106573053282094367475898923425324081)
def q11EdgeS000G035082F04LogP3 : Rat := ((486481991439236599788267116241523847274144798068340963151481608632489 : Rat) / 49874660204682093905751329513652455377367032323217228526214903951341156521)
def q11EdgeS000G035082F04LogP4 : Rat := ((38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481 : Rat) / 183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561)
def q11EdgeS000G035082F04LogP5 : Rat := ((3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649 : Rat) / 675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201)
def q11EdgeS000G035082F04LogP6 : Rat := ((236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121 : Rat) / 2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441)
theorem q11EdgeS000G035082F04LogH6_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 6 0 = q11EdgeS000G035082F04LogH6 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082F04LogH5_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 5 1 = q11EdgeS000G035082F04LogH5 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680950551075646625013241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH6)) = q11EdgeS000G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 5 0 q11EdgeS000G035082F04LogH6 q11EdgeS000G035082F04LogH5 q11EdgeS000G035082F04LogH6_exact hBridge32
theorem q11EdgeS000G035082F04LogH4_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 4 2 = q11EdgeS000G035082F04LogH4 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH4 = N3.frac (3745299098387390246595292) (33128554959680819625119169) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (1 : Int) * (3680950551075646625013241 : Int) = (7149838590193735731339 : Int) * 3680950551075646625013241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH5) = N3.frac (7149838590193735731339) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33128554959680819625119169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3680950551075646625013241 + (7149838590193735731339 : Int) * 9) * (33128554959680819625119169 : Int) = (3745299098387390246595292 : Int) * 9 * 3680950551075646625013241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH5)) = N3.frac (3745299098387390246595292) (33128554959680819625119169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33128554959680819625119169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33128554959680819625119169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3745299098387390246595292 : Int) * 33128554959680819625119169 = (3745299098387390246595292 : Int) * 33128554959680819625119169 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH5)) = q11EdgeS000G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 4 1 q11EdgeS000G035082F04LogH5 q11EdgeS000G035082F04LogH4 q11EdgeS000G035082F04LogH5_exact hBridge32
theorem q11EdgeS000G035082F04LogH3_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 3 3 = q11EdgeS000G035082F04LogH3 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH3 = N3.frac (13778500056126443631020977985240098911443293958645) (94845778716248746011372974660572331292463977268567) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH4 = N3.frac (3745299098387390246595292) (33128554959680819625119169) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33128554959680819625119169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (3745299098387390246595292 : Int) * (13549396959464106573053282094367475898923425324081 : Int) = (32729013808905293995385127267517573217124090652 : Int) * 3680950551075646625013241 * 33128554959680819625119169 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH4) = N3.frac (32729013808905293995385127267517573217124090652) (13549396959464106573053282094367475898923425324081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94845778716248746011372974660572331292463977268567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13549396959464106573053282094367475898923425324081 + (32729013808905293995385127267517573217124090652 : Int) * 7) * (94845778716248746011372974660572331292463977268567 : Int) = (13778500056126443631020977985240098911443293958645 : Int) * 7 * 13549396959464106573053282094367475898923425324081 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH4)) = N3.frac (13778500056126443631020977985240098911443293958645) (94845778716248746011372974660572331292463977268567) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94845778716248746011372974660572331292463977268567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94845778716248746011372974660572331292463977268567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13778500056126443631020977985240098911443293958645 : Int) * 94845778716248746011372974660572331292463977268567 = (13778500056126443631020977985240098911443293958645 : Int) * 94845778716248746011372974660572331292463977268567 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH4)) = q11EdgeS000G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 3 2 q11EdgeS000G035082F04LogH4 q11EdgeS000G035082F04LogH3 q11EdgeS000G035082F04LogH4_exact hBridge32
theorem q11EdgeS000G035082F04LogH2_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 2 4 = q11EdgeS000G035082F04LogH2 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH2 = N3.frac (354540894260670024361030695618716959101301393340399907403895366381694256672) (1745613107163873286701296532977835938207846131312602998417521638296940478235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH3 = N3.frac (13778500056126443631020977985240098911443293958645) (94845778716248746011372974660572331292463977268567) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94845778716248746011372974660572331292463977268567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349122621432774657340259306595567187641569226262520599683504327659388095647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (13778500056126443631020977985240098911443293958645 : Int) * (349122621432774657340259306595567187641569226262520599683504327659388095647 : Int) = (1083654565579073404154277804629954291946433415575861544078207744461232205 : Int) * 3680950551075646625013241 * 94845778716248746011372974660572331292463977268567 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH3) = N3.frac (1083654565579073404154277804629954291946433415575861544078207744461232205) (349122621432774657340259306595567187641569226262520599683504327659388095647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349122621432774657340259306595567187641569226262520599683504327659388095647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1745613107163873286701296532977835938207846131312602998417521638296940478235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349122621432774657340259306595567187641569226262520599683504327659388095647 + (1083654565579073404154277804629954291946433415575861544078207744461232205 : Int) * 5) * (1745613107163873286701296532977835938207846131312602998417521638296940478235 : Int) = (354540894260670024361030695618716959101301393340399907403895366381694256672 : Int) * 5 * 349122621432774657340259306595567187641569226262520599683504327659388095647 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH3)) = N3.frac (354540894260670024361030695618716959101301393340399907403895366381694256672) (1745613107163873286701296532977835938207846131312602998417521638296940478235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1745613107163873286701296532977835938207846131312602998417521638296940478235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1745613107163873286701296532977835938207846131312602998417521638296940478235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354540894260670024361030695618716959101301393340399907403895366381694256672 : Int) * 1745613107163873286701296532977835938207846131312602998417521638296940478235 = (354540894260670024361030695618716959101301393340399907403895366381694256672 : Int) * 1745613107163873286701296532977835938207846131312602998417521638296940478235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH3)) = q11EdgeS000G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 2 3 q11EdgeS000G035082F04LogH3 q11EdgeS000G035082F04LogH2 q11EdgeS000G035082F04LogH3_exact hBridge32
theorem q11EdgeS000G035082F04LogH1_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 1 5 = q11EdgeS000G035082F04LogH1 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH1 = N3.frac (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299) (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH2 = N3.frac (354540894260670024361030695618716959101301393340399907403895366381694256672) (1745613107163873286701296532977835938207846131312602998417521638296940478235) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1745613107163873286701296532977835938207846131312602998417521638296940478235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (354540894260670024361030695618716959101301393340399907403895366381694256672 : Int) * (6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635 : Int) = (27884011843454088287591024680412842353032020999437223457756858758250125971580436098700704902681888 : Int) * 3680950551075646625013241 * 1745613107163873286701296532977835938207846131312602998417521638296940478235 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH2) = N3.frac (27884011843454088287591024680412842353032020999437223457756858758250125971580436098700704902681888) (6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635 + (27884011843454088287591024680412842353032020999437223457756858758250125971580436098700704902681888 : Int) * 3) * (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 : Int) = (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299 : Int) * 3 * 6425515528779731162113142444697722179566959525500635994280143729963421784077007456502053495747309635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH2)) = N3.frac (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299) (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299 : Int) * 19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 = (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299 : Int) * 19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH2)) = q11EdgeS000G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 1 4 q11EdgeS000G035082F04LogH2 q11EdgeS000G035082F04LogH1 q11EdgeS000G035082F04LogH2_exact hBridge32
theorem q11EdgeS000G035082F04LogH0_exact : hsum (q11EdgeS000G035082F04LogY ^ 2) 0 6 = q11EdgeS000G035082F04LogH0 := by
  have hBridge1 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt2 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge6 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge8 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F04LogH0 = N3.frac (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692) (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F04LogH1 = N3.frac (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299) (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905) := rfl
  have hInt19 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78648224492131093044729 : Int) * (6509167564310093426975915518738960706626055588498947664653414306238172161991748764798155610455355299 : Int) * (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) = (170644823951586127180317357152219045663265581211441704062453598231825346783334098637489412157731567004490636433423131389657 : Int) * 3680950551075646625013241 * 19276546586339193486339427334093166538700878576501907982840431189890265352231022369506160487241928905 := rfl
  have hBridge23 : ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH1) = N3.frac (170644823951586127180317357152219045663265581211441704062453598231825346783334098637489412157731567004490636433423131389657) (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 + (170644823951586127180317357152219045663265581211441704062453598231825346783334098637489412157731567004490636433423131389657 : Int) * 1) * (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) = (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692 : Int) * 1 * 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH1)) = N3.frac (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692) (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692 : Int) * 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 = (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692 : Int) * 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F04LogY ^ 2) * q11EdgeS000G035082F04LogH1)) = q11EdgeS000G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 0 5 q11EdgeS000G035082F04LogH1 q11EdgeS000G035082F04LogH0 q11EdgeS000G035082F04LogH1_exact hBridge32
theorem q11EdgeS000G035082F04LogP0_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F04LogP0 := by
  have hBridge1 : q11EdgeS000G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082F04LogP1_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F04LogP1 := by
  have hBridge1 : q11EdgeS000G035082F04LogP1 = N3.frac (78648224492131093044729) (3680950551075646625013241) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78648224492131093044729 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP0 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78648224492131093044729 : Int) * 3680950551075646625013241 = (78648224492131093044729 : Int) * 3680950551075646625013241 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP0 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 0 q11EdgeS000G035082F04LogP0 q11EdgeS000G035082F04LogP1 q11EdgeS000G035082F04LogP0_exact hBridge19
theorem q11EdgeS000G035082F04LogP2_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F04LogP2 := by
  have hBridge1 : q11EdgeS000G035082F04LogP2 = N3.frac (6185543215764649128486389563991712319594683441) (13549396959464106573053282094367475898923425324081) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP1 = N3.frac (78648224492131093044729) (3680950551075646625013241) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78648224492131093044729 : Int) * (78648224492131093044729 : Int) * (13549396959464106573053282094367475898923425324081 : Int) = (6185543215764649128486389563991712319594683441 : Int) * 3680950551075646625013241 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP1 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (6185543215764649128486389563991712319594683441) (13549396959464106573053282094367475898923425324081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6185543215764649128486389563991712319594683441 : Int) * 13549396959464106573053282094367475898923425324081 = (6185543215764649128486389563991712319594683441 : Int) * 13549396959464106573053282094367475898923425324081 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP1 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 1 q11EdgeS000G035082F04LogP1 q11EdgeS000G035082F04LogP2 q11EdgeS000G035082F04LogP1_exact hBridge19
theorem q11EdgeS000G035082F04LogP3_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F04LogP3 := by
  have hBridge1 : q11EdgeS000G035082F04LogP3 = N3.frac (486481991439236599788267116241523847274144798068340963151481608632489) (49874660204682093905751329513652455377367032323217228526214903951341156521) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP2 = N3.frac (6185543215764649128486389563991712319594683441) (13549396959464106573053282094367475898923425324081) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (13549396959464106573053282094367475898923425324081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49874660204682093905751329513652455377367032323217228526214903951341156521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6185543215764649128486389563991712319594683441 : Int) * (78648224492131093044729 : Int) * (49874660204682093905751329513652455377367032323217228526214903951341156521 : Int) = (486481991439236599788267116241523847274144798068340963151481608632489 : Int) * 13549396959464106573053282094367475898923425324081 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP2 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (486481991439236599788267116241523847274144798068340963151481608632489) (49874660204682093905751329513652455377367032323217228526214903951341156521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49874660204682093905751329513652455377367032323217228526214903951341156521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49874660204682093905751329513652455377367032323217228526214903951341156521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486481991439236599788267116241523847274144798068340963151481608632489 : Int) * 49874660204682093905751329513652455377367032323217228526214903951341156521 = (486481991439236599788267116241523847274144798068340963151481608632489 : Int) * 49874660204682093905751329513652455377367032323217228526214903951341156521 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP2 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 2 q11EdgeS000G035082F04LogP2 q11EdgeS000G035082F04LogP3 q11EdgeS000G035082F04LogP2_exact hBridge19
theorem q11EdgeS000G035082F04LogP4_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F04LogP4 := by
  have hBridge1 : q11EdgeS000G035082F04LogP4 = N3.frac (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481) (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP3 = N3.frac (486481991439236599788267116241523847274144798068340963151481608632489) (49874660204682093905751329513652455377367032323217228526214903951341156521) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (49874660204682093905751329513652455377367032323217228526214903951341156521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486481991439236599788267116241523847274144798068340963151481608632489 : Int) * (78648224492131093044729 : Int) * (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 : Int) = (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481 : Int) * 49874660204682093905751329513652455377367032323217228526214903951341156521 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP3 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481) (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481 : Int) * 183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 = (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481 : Int) * 183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP3 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 3 q11EdgeS000G035082F04LogP3 q11EdgeS000G035082F04LogP4 q11EdgeS000G035082F04LogP3_exact hBridge19
theorem q11EdgeS000G035082F04LogP5_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F04LogP5 := by
  have hBridge1 : q11EdgeS000G035082F04LogP5 = N3.frac (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649) (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP4 = N3.frac (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481) (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38260944874092076682713988664486484005587312273870717656675621052818520116043667752999600481 : Int) * (78648224492131093044729 : Int) * (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 : Int) = (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649 : Int) * 183586157965135176060375498419934919416198843585732456979432677998954908116485927328630099878494561 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP4 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649) (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649 : Int) * 675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 = (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649 : Int) * 675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP4 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 4 q11EdgeS000G035082F04LogP4 q11EdgeS000G035082F04LogP5 q11EdgeS000G035082F04LogP4_exact hBridge19
theorem q11EdgeS000G035082F04LogP6_exact : (q11EdgeS000G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F04LogP6 := by
  have hBridge1 : q11EdgeS000G035082F04LogP6 = N3.frac (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121) (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441) := rfl
  have hBridge2 : q11EdgeS000G035082F04LogP5 = N3.frac (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649) (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201) := rfl
  have hBridge3 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hInt4 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge8 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge10 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge9.trans hBridge8
  have hInt11 : (675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3009155381738646065378321592195107784828305843643851588661205851673322266677941264642065883823260372201774862914649 : Int) * (78648224492131093044729 : Int) * (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 : Int) = (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121 : Int) * 675771569331625038358131408231123628563574072970525474371179959159029106423730606799648353423706110456432525772997771482201 * 3680950551075646625013241 := rfl
  have hBridge15 : (q11EdgeS000G035082F04LogP5 * (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121) (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121 : Int) * 2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 = (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121 : Int) * 2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 := rfl
  have hBridge19 : (q11EdgeS000G035082F04LogP5 * (q11EdgeS000G035082F04LogY ^ 2)) = q11EdgeS000G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04LogY ^ 2) 5 q11EdgeS000G035082F04LogP5 q11EdgeS000G035082F04LogP6 q11EdgeS000G035082F04LogP5_exact hBridge19
def q11EdgeS000G035082F04LogPositive : QI := ⟨((531123171739 : Rat) / 137438953472), ((531123171747 : Rat) / 137438953472)⟩
theorem q11EdgeS000G035082F04LogPositive_exact : logPos q11EdgeS000G035082F04LogArgument q11EdgeS000G035082F04LogK = q11EdgeS000G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082F04LogArgument q11EdgeS000G035082F04LogK q11EdgeS000G035082F04LogDown q11EdgeS000G035082F04LogUp q11EdgeS000G035082F04LogY q11EdgeS000G035082F04LogH0 q11EdgeS000G035082F04LogP6 q11EdgeS000G035082F04LogPositive
    q11EdgeS000G035082F04LogDown_exact q11EdgeS000G035082F04LogUp_exact q11EdgeS000G035082F04LogY_exact q11EdgeS000G035082F04LogH0_exact q11EdgeS000G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04LogDown = N3.frac (819068720053) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082F04LogUp = N3.frac (409534360027) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G035082F04LogY = N3.frac (-280442907723) (1918580347829) := rfl
  have hBridge7 : q11EdgeS000G035082F04LogH0 = N3.frac (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692) (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035) := rfl
  have hBridge8 : q11EdgeS000G035082F04LogP6 = N3.frac (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121) (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819068720053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819068720052 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918580347829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918580347828 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280442907723 : Int) * 1 < (0 : Int) * 1918580347829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280442907722 rfl
  have hBridge16 : q11EdgeS000G035082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082F04LogY) = N3.frac (280442907723) (1918580347829) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280442907723) (1918580347829))
  have hInt18 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280442907723 : Int) * (23822649750558462469714916645241546045388358135179833307053752168797844071613905336625181781987445432979629038488345133266692 : Int) * (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) = (-6680893165713215858111019050858111624652702890202714352140597344475084904816961058002833106724005863105603887379558189619687042105462316 : Int) * 1918580347829 * 23652004926606876342534599288089326999725092553968391602991298570566018724830571237987692369829713865975138402054922001877035 := rfl
  have hBridge22 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0) = N3.frac (-6680893165713215858111019050858111624652702890202714352140597344475084904816961058002833106724005863105603887379558189619687042105462316) (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6680893165713215858111019050858111624652702890202714352140597344475084904816961058002833106724005863105603887379558189619687042105462316 : Int) * (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) = (-13361786331426431716222038101716223249305405780405428704281194688950169809633922116005666213448011726211207774759116379239374084210924632 : Int) * 1 * 45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) = N3.frac (-13361786331426431716222038101716223249305405780405428704281194688950169809633922116005666213448011726211207774759116379239374084210924632) (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4772433563783326172104735721310773434591582418068034713111347035025268409315207341180667610188747823538700489806150859411971305052443074922092137989016976659589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280442907723 : Int) * (236664727994685472363061520891568252296106009429068564246103455070485704645089503021361222678029530173375673328857500447700565924666335121 : Int) * (4772433563783326172104735721310773434591582418068034713111347035025268409315207341180667610188747823538700489806150859411971305052443074922092137989016976659589 : Int) = (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 1918580347829 * 2487481730532499725169598773725568685382289062865146236169665510099492174899636000591675697852985809834616873334027470582686278261661016713820823441 := rfl
  have hBridge32 : ((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) = N3.frac (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483) (4772433563783326172104735721310773434591582418068034713111347035025268409315207341180667610188747823538700489806150859411971305052443074922092137989016976659589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918580347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280442907723 : Int) * (-280442907723 : Int) * (3680950551075646625013241 : Int) = (78648224492131093044729 : Int) * 1918580347829 * 1918580347829 := rfl
  have hBridge37 : (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) = N3.frac (78648224492131093044729) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082F04LogY ^ 2) = (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogY) := pow_two q11EdgeS000G035082F04LogY
  have hBridge39 : (q11EdgeS000G035082F04LogY ^ 2) = N3.frac (78648224492131093044729) (3680950551075646625013241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680950551075646625013241 - (78648224492131093044729 : Int) * 1) * (3680950551075646625013241 : Int) = (3602302326583515531968512 : Int) * 1 * 3680950551075646625013241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2)) = N3.frac (3602302326583515531968512) (3680950551075646625013241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4772433563783326172104735721310773434591582418068034713111347035025268409315207341180667610188747823538700489806150859411971305052443074922092137989016976659589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680950551075646625013241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4670464406336065846802836147143123770554611540509030275672038368579254311110068865601107395748034407940612091648486790181282433173026897833915875177030691586048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602302326583515531968512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 3680950551075646625013241 * (4670464406336065846802836147143123770554611540509030275672038368579254311110068865601107395748034407940612091648486790181282433173026897833915875177030691586048 : Int) = (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 4772433563783326172104735721310773434591582418068034713111347035025268409315207341180667610188747823538700489806150859411971305052443074922092137989016976659589 * (3602302326583515531968512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))) = N3.frac (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483) (4670464406336065846802836147143123770554611540509030275672038368579254311110068865601107395748034407940612091648486790181282433173026897833915875177030691586048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4670464406336065846802836147143123770554611540509030275672038368579254311110068865601107395748034407940612091648486790181282433173026897833915875177030691586048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * (2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 : Int) = (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 1 * 4670464406336065846802836147143123770554611540509030275672038368579254311110068865601107395748034407940612091648486790181282433173026897833915875177030691586048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2)))) = N3.frac (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483) (2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G035082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G035082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409534360027 : Int) * 1099511627776 - (819068720053 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819068720053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819068720053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819068720053 : Int) = (1 : Int) * 1099511627776 * (819068720053 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) / q11EdgeS000G035082F04LogDown) = N3.frac (1) (819068720053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13361786331426431716222038101716223249305405780405428704281194688950169809633922116005666213448011726211207774759116379239374084210924632 : Int) * 2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 - (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015) * (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) = (-24066596996827608920829939786622293367038290779225509962216138552143527621351120185791704914473965836112910483104520974364651582991130106905190325491487210975697 : Int) * 45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 * 2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) = N3.frac (-24066596996827608920829939786622293367038290779225509962216138552143527621351120185791704914473965836112910483104520974364651582991130106905190325491487210975697) (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24066596996827608920829939786622293367038290779225509962216138552143527621351120185791704914473965836112910483104520974364651582991130106905190325491487210975697 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) * (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Int) = (30121986646146944641885411017094036542067784577116829508631380093347466861270731118649401695108402880637218708697026539051429215132445951335385978884362689607298028334616690943 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogK : Rat) * L2.lo)) = N3.frac (30121986646146944641885411017094036542067784577116829508631380093347466861270731118649401695108402880637218708697026539051429215132445951335385978884362689607298028334616690943) (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13361786331426431716222038101716223249305405780405428704281194688950169809633922116005666213448011726211207774759116379239374084210924632 : Int) * 2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 + (66370944474302472760322728857166112067433240474542043276710088312643698928573467960895535069345090469881038146777776231070920997146079189903197039483 : Int) * 45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015) * (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) = (-24066596992181642807628766693399702347036662934505183128998195522773821439466061260791562157211278381258754150212848304090207246816165637104964782198263418211887 : Int) * 45378271838942642430003222849609556771955089059571894715938728488376942706493164404871189964928941734482125323680947502722706801187207015 * 2335232203168032923401418073571561885277305770254515137836019184289627155555034432800553697874017203970306045824243395090641216586513448916957937588515345793024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) = N3.frac (-24066596992181642807628766693399702347036662934505183128998195522773821439466061260791562157211278381258754150212848304090207246816165637104964782198263418211887) (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819068720053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24066596992181642807628766693399702347036662934505183128998195522773821439466061260791562157211278381258754150212848304090207246816165637104964782198263418211887 : Int) * 819068720053 + (1 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) * (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) = (-24066596992081854932558171402029879211644062372480426681002481636788176870481791188448596976812444172494863876055541299284174307878572346011104518209523946114607 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 * 819068720053 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) / q11EdgeS000G035082F04LogDown)) = N3.frac (-24066596992081854932558171402029879211644062372480426681002481636788176870481791188448596976812444172494863876055541299284174307878572346011104518209523946114607) (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24066596992081854932558171402029879211644062372480426681002481636788176870481791188448596976812444172494863876055541299284174307878572346011104518209523946114607 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840) * (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Int) = (30121986646599535010991910416971365516725656414942138430170867085907738976006801086495693202860638187806767018366761807445350260887417348150029882880365944415118459747655728897 : Int) * 81733127110881152319049632575004665984705701958908029824260671450136950444426205148019379425590602138960711603848518828172442580527970712093527815598037102755840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) / q11EdgeS000G035082F04LogDown)) + ((q11EdgeS000G035082F04LogK : Rat) * L2.hi)) = N3.frac (30121986646599535010991910416971365516725656414942138430170867085907738976006801086495693202860638187806767018366761807445350260887417348150029882880365944415118459747655728897) (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248985373912 : Int) * 7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 ≤ (30121986646146944641885411017094036542067784577116829508631380093347466861270731118649401695108402880637218708697026539051429215132445951335385978884362689607298028334616690943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 619890059349035582112622580916763944572756042586166178424293393277424621955040168273424132807097050389523526704938613172428554107625636857977645568242335349768267756646432768 rfl
  have hInt115 : (30121986646146944641885411017094036542067784577116829508631380093347466861270731118649401695108402880637218708697026539051429215132445951335385978884362689607298028334616690943 : Int) * 1099511627776 < ((4248985373912 : Int)+1) * 7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7174788353172436616283071443646516731764076190738650508612284923424173587848179164232696494175649277865244044157690211840965094090308581748353971367300448650231732243353567231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogK : Rat) * L2.lo))) = N3.frac (4248985373912) 1099511627776 := root129_rdn_cert (4248985373912 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248985373976 : Int)-1) * 7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 < (30121986646599535010991910416971365516725656414942138430170867085907738976006801086495693202860638187806767018366761807445350260887417348150029882880365944415118459747655728897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7183523522524104943473014678555798434646425595059125945043454104034864372056178874053390121463503553979112477155696838601404073627310101100095470569787541010884679592231043071 rfl
  have hInt119 : (30121986646599535010991910416971365516725656414942138430170867085907738976006801086495693202860638187806767018366761807445350260887417348150029882880365944415118459747655728897 : Int) * 1099511627776 ≤ (4248985373976 : Int) * 7794678412521472198395694024563280676336832233324816687036578316701598209803219332506120626982746328254767570862628825013393648197934218606331616935542784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611154889997367254922679346007482241690406638265690741993124212666733837747040458452730505519242774275655093706931986411989574570624117506236146365755242989115320407768956928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) / q11EdgeS000G035082F04LogDown)) + ((q11EdgeS000G035082F04LogK : Rat) * L2.hi))) = N3.frac (4248985373976) 1099511627776 := root129_rup_cert (4248985373976 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082F04LogPositive.lo = N3.frac (531123171739) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G035082F04LogPositive.hi = N3.frac (531123171747) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248985373912 : Int) * 137438953472 = (531123171739 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogK : Rat) * L2.lo))) = q11EdgeS000G035082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248985373976 : Int) * 137438953472 = (531123171747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082F04LogY * q11EdgeS000G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F04LogY) * q11EdgeS000G035082F04LogP6) / ((1 : Rat) - (q11EdgeS000G035082F04LogY ^ 2))))) + ((q11EdgeS000G035082F04LogUp - q11EdgeS000G035082F04LogDown) / q11EdgeS000G035082F04LogDown)) + ((q11EdgeS000G035082F04LogK : Rat) * L2.hi))) = q11EdgeS000G035082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082F04LogValue : QI := ⟨((531123171739 : Rat) / 137438953472), ((531123171747 : Rat) / 137438953472)⟩
theorem q11EdgeS000G035082F04LogValue_exact : logI q11EdgeS000G035082F04LogArgument = q11EdgeS000G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082F04LogArgument q11EdgeS000G035082F04LogK q11EdgeS000G035082F04LogPositive q11EdgeS000G035082F04LogValue q11EdgeS000G035082F04LogK_exact q11EdgeS000G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04LogArgument = N3.frac (119367067453998039041468722380133438779641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (119367067453998039041468722380133438779641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119367067453998039041468722380133438779640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F04LogPositive.lo = N3.frac (531123171739) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G035082F04LogPositive.hi = N3.frac (531123171747) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G035082F04LogValue.lo = N3.frac (531123171739) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G035082F04LogValue.hi = N3.frac (531123171747) (137438953472) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (531123171739 : Int) * 137438953472 = (531123171739 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G035082F04LogPositive.lo = q11EdgeS000G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531123171747 : Int) * 137438953472 = (531123171747 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G035082F04LogPositive.hi = q11EdgeS000G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082F04AtanMagnitude : Rat := ((3881812593998348861 : Rat) / 35038145000000000)
def q11EdgeS000G035082F04AtanReduced : Rat := ((35038145000000000 : Rat) / 3881812593998348861)
def q11EdgeS000G035082F04AtanRatio : Rat := ((35038145000000000 : Rat) / 3881812593998348861)
def q11EdgeS000G035082F04AtanDown : Rat := ((2481112039 : Rat) / 274877906944)
def q11EdgeS000G035082F04AtanUp : Rat := ((9924448157 : Rat) / 1099511627776)
def q11EdgeS000G035082F04AtanIndex : Nat := 0
theorem q11EdgeS000G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082F04AtanArgument = q11EdgeS000G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082F04AtanArgument = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35038145000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35038144999999999 rfl
  have hInt5 : (0 : Int) * 35038145000000000 ≤ (3881812593998348861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3881812593998348861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082F04AtanMagnitude = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hInt8 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3881812593998348861 : Int) * 35038145000000000 = (3881812593998348861 : Int) * 35038145000000000 := rfl
  have hBridge11 : q11EdgeS000G035082F04AtanArgument = q11EdgeS000G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082F04AtanMagnitude = q11EdgeS000G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G035082F04AtanMagnitude = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (35038145000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35038144999999999 rfl
  have hInt5 : (1 : Int) * 35038145000000000 < (3881812593998348861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3846774448998348860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (35038145000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 35038145000000000 * (3881812593998348861 : Int) = (35038145000000000 : Int) * 1 * (3881812593998348861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082F04AtanMagnitude) = N3.frac (35038145000000000) (3881812593998348861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082F04AtanReduced = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hInt14 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35038145000000000 : Int) * 3881812593998348861 = (35038145000000000 : Int) * 3881812593998348861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082F04AtanMagnitude) = q11EdgeS000G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082F04AtanIndex_exact : atIdx q11EdgeS000G035082F04AtanReduced = q11EdgeS000G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G035082F04AtanReduced = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3881812593998348861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3881812593998348860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (35038145000000000 : Int) * 8 < (1 : Int) * 3881812593998348861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3601507433998348860 rfl
  have hBridge13 : q11EdgeS000G035082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082F04AtanIndex]
theorem q11EdgeS000G035082F04AtanRatio_exact : (q11EdgeS000G035082F04AtanReduced - (q11EdgeS000G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082F04AtanReduced * ((q11EdgeS000G035082F04AtanIndex : Rat) / 4)) = q11EdgeS000G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G035082F04AtanReduced = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((35038145000000000 : Int) * 1 - (0 : Int) * 3881812593998348861) * (3881812593998348861 : Int) = (35038145000000000 : Int) * 3881812593998348861 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082F04AtanReduced - ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (35038145000000000) (3881812593998348861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35038145000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3881812593998348861 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082F04AtanReduced * ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082F04AtanReduced * ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (35038145000000000 : Int) * 1 * (3881812593998348861 : Int) = (35038145000000000 : Int) * 3881812593998348861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F04AtanReduced - ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F04AtanReduced * ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35038145000000000) (3881812593998348861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082F04AtanRatio = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hInt35 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3881812593998348861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (35038145000000000 : Int) * 3881812593998348861 = (35038145000000000 : Int) * 3881812593998348861 := rfl
  have hBridge38 : ((q11EdgeS000G035082F04AtanReduced - ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F04AtanReduced * ((q11EdgeS000G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082F04AtanDown_exact : rdn q11EdgeS000G035082F04AtanRatio = q11EdgeS000G035082F04AtanDown := by
  have hBridge1 : q11EdgeS000G035082F04AtanRatio = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hInt2 : 0 < (3881812593998348861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9924448156 : Int) * 3881812593998348861 ≤ (35038145000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2757025499403849684 rfl
  have hInt4 : (35038145000000000 : Int) * 1099511627776 < ((9924448156 : Int)+1) * 3881812593998348861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124787094594499176 rfl
  have hBridge5 : (rdn q11EdgeS000G035082F04AtanRatio) = N3.frac (9924448156) 1099511627776 := root129_rdn_cert (9924448156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9924448156 : Int) * 274877906944 = (2481112039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082F04AtanRatio) = q11EdgeS000G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082F04AtanUp_exact : rup q11EdgeS000G035082F04AtanRatio = q11EdgeS000G035082F04AtanUp := by
  have hBridge1 : q11EdgeS000G035082F04AtanRatio = N3.frac (35038145000000000) (3881812593998348861) := rfl
  have hInt2 : 0 < (3881812593998348861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9924448157 : Int)-1) * 3881812593998348861 < (35038145000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2757025499403849683 rfl
  have hInt4 : (35038145000000000 : Int) * 1099511627776 ≤ (9924448157 : Int) * 3881812593998348861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124787094594499177 rfl
  have hBridge5 : (rup q11EdgeS000G035082F04AtanRatio) = N3.frac (9924448157) 1099511627776 := root129_rup_cert (9924448157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F04AtanUp = N3.frac (9924448157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9924448157 : Int) * 1099511627776 = (9924448157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082F04AtanRatio) = q11EdgeS000G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082F04AtanH0 : Rat := ((1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059 : Rat) / (495 * 2 ^ 380))
def q11EdgeS000G035082F04AtanH1 : Rat := ((5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741 : Rat) / (495 * 2 ^ 304))
def q11EdgeS000G035082F04AtanH2 : Rat := ((42702070490213909077013403562312664483640378641627393151795001239726019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G035082F04AtanH3 : Rat := ((565154273848045208357319357316472488742638522975 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G035082F04AtanH4 : Rat := ((831081097732506920972807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F04AtanP1 : Rat := ((6155916950070737521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G035082F04AtanP2 : Rat := ((37895313496168211109054765696877225441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G035082F04AtanP3 : Rat := ((233280402679306271351645312884544268939856057319054471761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G035082F04AtanP4 : Rat := ((1436054784972868567438308675609188166896940454610101696278420068346337644481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G035082F04AtanP5 : Rat := ((8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G035082F04AtanP6 : Rat := ((54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G035082F04AtanH6_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 6 0 = q11EdgeS000G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082F04AtanH5_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 5 1 = q11EdgeS000G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6155916950070737521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH6)) = q11EdgeS000G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 5 0 q11EdgeS000G035082F04AtanH6 q11EdgeS000G035082F04AtanH5 q11EdgeS000G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_83074ec2858445f9 : q11EdgeS000G035082F04AtanH4 = N3.frac (831081097732506920972807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanH4_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 4 2 = q11EdgeS000G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH4 = N3.frac (831081097732506920972807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83074ec2858445f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6155916950070737521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-6155916950070737521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH5) = N3.frac (-6155916950070737521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-6155916950070737521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831081097732506920972807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH5)) = N3.frac (831081097732506920972807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831081097732506920972807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831081097732506920972807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH5)) = q11EdgeS000G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 4 1 q11EdgeS000G035082F04AtanH5 q11EdgeS000G035082F04AtanH4 q11EdgeS000G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92dc37fd82709836 : q11EdgeS000G035082F04AtanH3 = N3.frac (565154273848045208357319357316472488742638522975) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanH3_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 3 3 = q11EdgeS000G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH3 = N3.frac (565154273848045208357319357316472488742638522975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92dc37fd82709836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH4 = N3.frac (831081097732506920972807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83074ec2858445f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6155916950070737521 : Int) * (831081097732506920972807 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-5116066216414934537412369361083609275591447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH4) = N3.frac (-5116066216414934537412369361083609275591447) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-5116066216414934537412369361083609275591447 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565154273848045208357319357316472488742638522975 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH4)) = N3.frac (565154273848045208357319357316472488742638522975) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565154273848045208357319357316472488742638522975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565154273848045208357319357316472488742638522975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH4)) = q11EdgeS000G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 3 2 q11EdgeS000G035082F04AtanH4 q11EdgeS000G035082F04AtanH3 q11EdgeS000G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_002d4df3b3720658 : q11EdgeS000G035082F04AtanH2 = N3.frac (42702070490213909077013403562312664483640378641627393151795001239726019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanH2_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 2 4 = q11EdgeS000G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH2 = N3.frac (42702070490213909077013403562312664483640378641627393151795001239726019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_002d4df3b3720658
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH3 = N3.frac (565154273848045208357319357316472488742638522975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_92dc37fd82709836
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6155916950070737521 : Int) * (565154273848045208357319357316472488742638522975 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-497006110540871547829667105286100680171624735374731654623479006425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH3) = N3.frac (-497006110540871547829667105286100680171624735374731654623479006425) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-497006110540871547829667105286100680171624735374731654623479006425 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42702070490213909077013403562312664483640378641627393151795001239726019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH3)) = N3.frac (42702070490213909077013403562312664483640378641627393151795001239726019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42702070490213909077013403562312664483640378641627393151795001239726019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42702070490213909077013403562312664483640378641627393151795001239726019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH3)) = q11EdgeS000G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 2 3 q11EdgeS000G035082F04AtanH3 q11EdgeS000G035082F04AtanH2 q11EdgeS000G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31954c688a4179da : q11EdgeS000G035082F04AtanH1 = N3.frac (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanH1_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 1 5 = q11EdgeS000G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH1 = N3.frac (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_31954c688a4179da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH2 = N3.frac (42702070490213909077013403562312664483640378641627393151795001239726019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_002d4df3b3720658
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6155916950070737521 : Int) * (42702070490213909077013403562312664483640378641627393151795001239726019 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-262870399533823250620990653054258238746275371496889510528058840254150768806012195303258899 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH2) = N3.frac (-262870399533823250620990653054258238746275371496889510528058840254150768806012195303258899) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-262870399533823250620990653054258238746275371496889510528058840254150768806012195303258899 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH2)) = N3.frac (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH2)) = q11EdgeS000G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 1 4 q11EdgeS000G035082F04AtanH2 q11EdgeS000G035082F04AtanH1 q11EdgeS000G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1697b6602d59b51a : q11EdgeS000G035082F04AtanH0 = N3.frac (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanH0_exact : hsum (-q11EdgeS000G035082F04AtanDown ^ 2) 0 6 = q11EdgeS000G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge8 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (-6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F04AtanH0 = N3.frac (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1697b6602d59b51a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F04AtanH1 = N3.frac (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_31954c688a4179da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6155916950070737521 : Int) * (5377512107123509444498075626747704086937130283906574812168882727455312480606402892128865813741 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-33103517929452219408476191492001945921467207778610297181811068742318255864391409285343564164400191190155686076061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH1) = N3.frac (-33103517929452219408476191492001945921467207778610297181811068742318255864391409285343564164400191190155686076061) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-33103517929452219408476191492001945921467207778610297181811068742318255864391409285343564164400191190155686076061 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH1)) = N3.frac (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F04AtanDown ^ 2)) * q11EdgeS000G035082F04AtanH1)) = q11EdgeS000G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F04AtanDown ^ 2) 0 5 q11EdgeS000G035082F04AtanH1 q11EdgeS000G035082F04AtanH0 q11EdgeS000G035082F04AtanH1_exact hBridge33
theorem q11EdgeS000G035082F04AtanP0_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01509fea359336ba : q11EdgeS000G035082F04AtanP1 = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP1_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP1 = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_01509fea359336ba
  have hBridge2 : q11EdgeS000G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP0 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6155916950070737521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (6155916950070737521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP0 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 0 q11EdgeS000G035082F04AtanP0 q11EdgeS000G035082F04AtanP1 q11EdgeS000G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6cdffa06dff56286 : q11EdgeS000G035082F04AtanP2 = N3.frac (37895313496168211109054765696877225441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP2_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP2 = N3.frac (37895313496168211109054765696877225441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6cdffa06dff56286
  have hBridge2 : q11EdgeS000G035082F04AtanP1 = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_01509fea359336ba
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6155916950070737521 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (37895313496168211109054765696877225441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP1 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (37895313496168211109054765696877225441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37895313496168211109054765696877225441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (37895313496168211109054765696877225441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP1 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 1 q11EdgeS000G035082F04AtanP1 q11EdgeS000G035082F04AtanP2 q11EdgeS000G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f557fbeb01ce435 : q11EdgeS000G035082F04AtanP3 = N3.frac (233280402679306271351645312884544268939856057319054471761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP3_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP3 = N3.frac (233280402679306271351645312884544268939856057319054471761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f557fbeb01ce435
  have hBridge2 : q11EdgeS000G035082F04AtanP2 = N3.frac (37895313496168211109054765696877225441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6cdffa06dff56286
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37895313496168211109054765696877225441 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (233280402679306271351645312884544268939856057319054471761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP2 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (233280402679306271351645312884544268939856057319054471761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233280402679306271351645312884544268939856057319054471761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (233280402679306271351645312884544268939856057319054471761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP2 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 2 q11EdgeS000G035082F04AtanP2 q11EdgeS000G035082F04AtanP3 q11EdgeS000G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e307ac738e3ecfd4 : q11EdgeS000G035082F04AtanP4 = N3.frac (1436054784972868567438308675609188166896940454610101696278420068346337644481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP4_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP4 = N3.frac (1436054784972868567438308675609188166896940454610101696278420068346337644481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e307ac738e3ecfd4
  have hBridge2 : q11EdgeS000G035082F04AtanP3 = N3.frac (233280402679306271351645312884544268939856057319054471761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2f557fbeb01ce435
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233280402679306271351645312884544268939856057319054471761 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1436054784972868567438308675609188166896940454610101696278420068346337644481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP3 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (1436054784972868567438308675609188166896940454610101696278420068346337644481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1436054784972868567438308675609188166896940454610101696278420068346337644481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1436054784972868567438308675609188166896940454610101696278420068346337644481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP3 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 3 q11EdgeS000G035082F04AtanP3 q11EdgeS000G035082F04AtanP4 q11EdgeS000G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_04734af074810158 : q11EdgeS000G035082F04AtanP5 = N3.frac (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP5_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP5 = N3.frac (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_04734af074810158
  have hBridge2 : q11EdgeS000G035082F04AtanP4 = N3.frac (1436054784972868567438308675609188166896940454610101696278420068346337644481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e307ac738e3ecfd4
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1436054784972868567438308675609188166896940454610101696278420068346337644481 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP4 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP4 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 4 q11EdgeS000G035082F04AtanP4 q11EdgeS000G035082F04AtanP5 q11EdgeS000G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_928348485b7b19e8 : q11EdgeS000G035082F04AtanP6 = N3.frac (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanP6_exact : (q11EdgeS000G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G035082F04AtanP6 = N3.frac (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_928348485b7b19e8
  have hBridge2 : q11EdgeS000G035082F04AtanP5 = N3.frac (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_04734af074810158
  have hBridge3 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2481112039 : Int) * (2481112039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6155916950070737521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F04AtanDown ^ 2) = (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanDown) := pow_two q11EdgeS000G035082F04AtanDown
  have hBridge10 : (q11EdgeS000G035082F04AtanDown ^ 2) = N3.frac (6155916950070737521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8840233992044669859924871230234060288485691783423854503587809633506008737515132347349565271601 : Int) * (6155916950070737521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F04AtanP5 * (q11EdgeS000G035082F04AtanDown ^ 2)) = N3.frac (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F04AtanP5 * (q11EdgeS000G035082F04AtanDown ^ 2)) = q11EdgeS000G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F04AtanDown ^ 2) 5 q11EdgeS000G035082F04AtanP5 q11EdgeS000G035082F04AtanP6 q11EdgeS000G035082F04AtanP5_exact hBridge19
def q11EdgeS000G035082F04AtanSeries : QI := ⟨((2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Rat) / (6435 * 2 ^ 494)), ((2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G035082F04AtanShifted : QI := ⟨((2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Rat) / (6435 * 2 ^ 494)), ((2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS000G035082F04AtanPositive : QI := ⟨((9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Rat) / (122737884521484375 * 2 ^ 494)), ((9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G035082F04AtanValue : QI := ⟨((1717184647533 : Rat) / 1099511627776), ((1717184647535 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55f260a043395fe8 : q11EdgeS000G035082F04AtanSeries.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8289d75a44d7b344 : q11EdgeS000G035082F04AtanSeries.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanSeries_exact : atser q11EdgeS000G035082F04AtanRatio = q11EdgeS000G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082F04AtanRatio q11EdgeS000G035082F04AtanDown q11EdgeS000G035082F04AtanUp q11EdgeS000G035082F04AtanH0 q11EdgeS000G035082F04AtanP6 q11EdgeS000G035082F04AtanSeries
    q11EdgeS000G035082F04AtanDown_exact q11EdgeS000G035082F04AtanUp_exact q11EdgeS000G035082F04AtanH0_exact q11EdgeS000G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04AtanDown = N3.frac (2481112039) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G035082F04AtanUp = N3.frac (9924448157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F04AtanH0 = N3.frac (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1697b6602d59b51a
  have hBridge7 : q11EdgeS000G035082F04AtanP6 = N3.frac (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_928348485b7b19e8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2481112039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2481112039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (2481112039 : Int) * (1218966463183024748410474326906701050148732966472246145992468516125109699049830561881343518696337677446264897764041059 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (3024392366940652963716173966188637605297964103710473272193265238686475304508201467993935893732104996721226613425466452775209301 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) = N3.frac (3024392366940652963716173966188637605297964103710473272193265238686475304508201467993935893732104996721226613425466452775209301) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2481112039 : Int) * (54419746274219284585522814199919706834281937556626657653699505496121414373411637695238636592818368704690746441121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) = N3.frac (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat)) = N3.frac (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((3024392366940652963716173966188637605297964103710473272193265238686475304508201467993935893732104996721226613425466452775209301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) - ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat))) = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((3024392366940652963716173966188637605297964103710473272193265238686475304508201467993935893732104996721226613425466452775209301 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (135021487640290862311107779420580937459887493191992644532925335974773509007579255788362794228387595533549046766961717755719 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2970716142094965219341542585086554264745244878500806598786537007764967365267033776569139905293053030931758519274980714761384808516376963544458820672073 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) + ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat))) = N3.frac (2970716142094965219341542585086554264745244878500806598786537007764967365267033776569139905293053030931758519274980714761384808516376963544458820672073) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9924448157 : Int) * 274877906944 - (2481112039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G035082F04AtanUp - q11EdgeS000G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2970716142094965219341542585086554264745244878500806598786537007764967365267033776569139905293053030931758519274980714761384808516376963544458820672073 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) + ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F04AtanUp - q11EdgeS000G035082F04AtanDown)) = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082F04AtanSeries.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55f260a043395fe8
  have hBridge52 : q11EdgeS000G035082F04AtanSeries.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8289d75a44d7b344
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) - ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat))) = q11EdgeS000G035082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanH0) + ((q11EdgeS000G035082F04AtanDown * q11EdgeS000G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F04AtanUp - q11EdgeS000G035082F04AtanDown)) = q11EdgeS000G035082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_22d0422d02b5eb68 : q11EdgeS000G035082F04AtanShifted.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7340ea5603e76092 : q11EdgeS000G035082F04AtanShifted.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanShifted_exact : atanS q11EdgeS000G035082F04AtanReduced = q11EdgeS000G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082F04AtanReduced q11EdgeS000G035082F04AtanRatio q11EdgeS000G035082F04AtanIndex q11EdgeS000G035082F04AtanSeries q11EdgeS000G035082F04AtanShifted
    q11EdgeS000G035082F04AtanIndex_exact q11EdgeS000G035082F04AtanRatio_exact q11EdgeS000G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04AtanSeries.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55f260a043395fe8
  have hBridge5 : q11EdgeS000G035082F04AtanSeries.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8289d75a44d7b344
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082F04AtanSeries.lo) = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082F04AtanSeries.hi) = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082F04AtanShifted.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d0422d02b5eb68
  have hBridge17 : q11EdgeS000G035082F04AtanShifted.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7340ea5603e76092
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082F04AtanSeries.lo) = q11EdgeS000G035082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082F04AtanSeries.hi) = q11EdgeS000G035082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9915413242e26446 : q11EdgeS000G035082F04AtanPositive.lo = N3.frac (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b00a05929b27ab8 : q11EdgeS000G035082F04AtanPositive.hi = N3.frac (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F04AtanPositive_exact : atanP q11EdgeS000G035082F04AtanMagnitude = q11EdgeS000G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082F04AtanMagnitude q11EdgeS000G035082F04AtanReduced q11EdgeS000G035082F04AtanShifted q11EdgeS000G035082F04AtanPositive
    q11EdgeS000G035082F04AtanReduced_exact q11EdgeS000G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04AtanMagnitude = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35038145000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35038144999999999 rfl
  have hInt7 : (1 : Int) * 35038145000000000 < (3881812593998348861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3846774448998348860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082F04AtanShifted.lo = N3.frac (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d0422d02b5eb68
  have hBridge24 : q11EdgeS000G035082F04AtanShifted.hi = N3.frac (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7340ea5603e76092
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (2970716142394306479555445326890387781785840665929010256772002077711296288897588260985761706035711553257714906115525151659709471236523853879187480599113 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F04AtanShifted.hi) = N3.frac (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (2970716142094965219341542451415281500857291190504104972411408922476349105194315688973057290267279113428295288795814428657665230302820664252358242510263 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F04AtanShifted.lo) = N3.frac (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082F04AtanPositive.lo = N3.frac (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9915413242e26446
  have hBridge46 : q11EdgeS000G035082F04AtanPositive.hi = N3.frac (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b00a05929b27ab8
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F04AtanShifted.hi) = q11EdgeS000G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F04AtanShifted.lo) = q11EdgeS000G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082F04AtanValue_exact : atanI q11EdgeS000G035082F04AtanArgument = q11EdgeS000G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082F04AtanArgument q11EdgeS000G035082F04AtanMagnitude q11EdgeS000G035082F04AtanPositive q11EdgeS000G035082F04AtanValue
    q11EdgeS000G035082F04AtanMagnitude_exact q11EdgeS000G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04AtanArgument = N3.frac (3881812593998348861) (35038145000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35038145000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35038144999999999 rfl
  have hInt7 : (0 : Int) * 35038145000000000 ≤ (3881812593998348861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3881812593998348861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F04AtanPositive.lo = N3.frac (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9915413242e26446
  have hBridge10 : q11EdgeS000G035082F04AtanPositive.hi = N3.frac (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b00a05929b27ab8
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1717184647533 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 689630028440251033984948014645227470606480179115533715631781312048747809224662493992130721284504273074108006301279071017609059263876912774580864607340711185150377984 rfl
  have hInt13 : (9804233864069509506093129378225424070147713232082259185988731313429198554772176784496836927647883327475927215901390811211668691953733915411283362272711601318412559259 : Int) * 1099511627776 < ((1717184647533 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5588011196960814593808982664641967897359841398399806708049054636447898171808209932718547332844736612680106463000674559711205854328691873458537036192659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G035082F04AtanPositive.lo) = N3.frac (1717184647533) 1099511627776 := root129_rdn_cert (1717184647533 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1717184647535 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 689630062951951448946963142280266342884916202805947481028565479789403793747481590066758865974757923814162781525298282886784355891712524064492986849460923726810841087 rfl
  have hInt17 : (9804233864075218987558651168860850462299754889328199734444937760245664477771151806448424779741013701416529777950138187572699214086119064836801468634056136228582055013 : Int) * 1099511627776 ≤ (1717184647535 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5588011162449114178846967537006929025081405374709392942652270468707242187285390836643919188154482961940051687776655347842030557700856262168624913950539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G035082F04AtanPositive.hi) = N3.frac (1717184647535) 1099511627776 := root129_rup_cert (1717184647535 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082F04AtanValue.lo = N3.frac (1717184647533) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082F04AtanValue.hi = N3.frac (1717184647535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717184647533 : Int) * 1099511627776 = (1717184647533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082F04AtanPositive.lo) = q11EdgeS000G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717184647535 : Int) * 1099511627776 = (1717184647535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082F04AtanPositive.hi) = q11EdgeS000G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082F04 : EV := ⟨⟨((3592002371353 : Rat) / 549755813888), ((449000296433 : Rat) / 68719476736)⟩, ⟨((531123171739 : Rat) / 274877906944), ((531123171747 : Rat) / 274877906944)⟩, ⟨((1717184647533 : Rat) / 1099511627776), ((1717184647535 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082F04AtU_exact : edge q11EdgeS000G035082F04U q11EdgeS000G035082Y = q11EdgeS000G035082F04 := by
  refine q11Edge082_exact q11EdgeS000G035082F04U q11EdgeS000G035082Y q11EdgeS000G035082F04LogArgument q11EdgeS000G035082F04AtanArgument q11EdgeS000G035082F04LogValue q11EdgeS000G035082F04AtanValue q11EdgeS000G035082F04
    q11EdgeS000G035082F04LogArgument_exact q11EdgeS000G035082F04AtanArgument_exact q11EdgeS000G035082F04LogValue_exact q11EdgeS000G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F04U = N3.frac (345481320865853048629) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (345481320865853048629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345481320865853048629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082F04LogValue.lo = N3.frac (531123171739) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G035082F04LogValue.hi = N3.frac (531123171747) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (531123171739 : Int) * (274877906944 : Int) = (531123171739 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) = N3.frac (531123171739) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531123171747 : Int) * (274877906944 : Int) = (531123171747 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) = N3.frac (531123171747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082F04AtanValue.lo = N3.frac (1717184647533) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082F04AtanValue.hi = N3.frac (1717184647535) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((531123171739 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256245264795 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (256245264795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (345481320865853048629 : Int) * (256245264795 : Int) * (2750817946719510773287092224000 : Int) = (17705590509399374623899223343211 : Int) * 50037086961665605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (17705590509399374623899223343211) (2750817946719510773287092224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1717184647533 : Int) * (171926121669969423330443264 : Int) = (16733937049409775060515625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.lo) = N3.frac (16733937049409775060515625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750817946719510773287092224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17705590509399374623899223343211 : Int) * 171926121669969423330443264 + (16733937049409775060515625 : Int) * 2750817946719510773287092224000) * (2750817946719510773287092224000 : Int) = (17973333502189931024867473343211 : Int) * 2750817946719510773287092224000 * 171926121669969423330443264 := rfl
  have hBridge57 : ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.lo)) = N3.frac (17973333502189931024867473343211) (2750817946719510773287092224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531123171747 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256245264803 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (256245264803) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (345481320865853048629 : Int) * (256245264803 : Int) * (13754089733597553866435461120000 : Int) = (88527952549760723686422941105087 : Int) * 50037086961665605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (88527952549760723686422941105087) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1717184647535 : Int) * (171926121669969423330443264 : Int) = (16733937049429265028671875 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.hi) = N3.frac (16733937049429265028671875) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((88527952549760723686422941105087 : Int) * 171926121669969423330443264 + (16733937049429265028671875 : Int) * 13754089733597553866435461120000) * (13754089733597553866435461120000 : Int) = (89866667513715064888716691105087 : Int) * 13754089733597553866435461120000 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.hi)) = N3.frac (89866667513715064888716691105087) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750817946719510773287092224000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7184004742706 : Int) * 2750817946719510773287092224000 ≤ (17973333502189931024867473343211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19712270667479722202010484736 rfl
  have hInt80 : (17973333502189931024867473343211 : Int) * 1099511627776 < ((7184004742706 : Int)+1) * 2750817946719510773287092224000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2731105676052031051085081739263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.lo))) = N3.frac (7184004742706) 1099511627776 := root129_rdn_cert (7184004742706 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13754089733597553866435461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7184004742928 : Int)-1) * 13754089733597553866435461120000 < (89866667513715064888716691105087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044921728633575432484145856511 rfl
  have hInt84 : (89866667513715064888716691105087 : Int) * 1099511627776 ≤ (7184004742928 : Int) * 13754089733597553866435461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12709168004963978433951315263488 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.hi))) = N3.frac (7184004742928) 1099511627776 := root129_rup_cert (7184004742928 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082F04.g.lo = N3.frac (3592002371353) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7184004742706 : Int) * 549755813888 = (3592002371353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.lo))) = q11EdgeS000G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082F04.g.hi = N3.frac (449000296433) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7184004742928 : Int) * 68719476736 = (449000296433 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F04AtanValue.hi))) = q11EdgeS000G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082F04.l.lo = N3.frac (531123171739) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (531123171739 : Int) * 274877906944 = (531123171739 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.lo) = q11EdgeS000G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082F04.l.hi = N3.frac (531123171747) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531123171747 : Int) * 274877906944 = (531123171747 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F04LogValue.hi) = q11EdgeS000G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082F04.a.lo = N3.frac (1717184647533) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717184647533 : Int) * 1099511627776 = (1717184647533 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082F04AtanValue.lo = q11EdgeS000G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082F04.a.hi = N3.frac (1717184647535) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717184647535 : Int) * 1099511627776 = (1717184647535 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082F04AtanValue.hi = q11EdgeS000G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082F04_exact : edge (q11EdgeS000G035082X + frequencyEdge 4) q11EdgeS000G035082Y = q11EdgeS000G035082F04 := by
  rw [q11EdgeS000G035082F04U_exact]
  exact q11EdgeS000G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
