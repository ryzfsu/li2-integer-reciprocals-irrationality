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
def q11EdgeS000G018082P04U : Rat := ((13249749857704808179 : Rat) / 8001610911236605000)
def q11EdgeS000G018082P04LogArgument : Rat := ((175623453528675626831332115375185296041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082P04AtanArgument : Rat := ((13249749857704808179 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082P04U_exact : q11EdgeS000G018082X - pinnedEdge 4 = q11EdgeS000G018082P04U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (24 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (13249749857704808179 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 4) = N3.frac (13249749857704808179) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P04U = N3.frac (13249749857704808179) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13249749857704808179 : Int) * 8001610911236605000 = (13249749857704808179 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 4) = q11EdgeS000G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P04LogArgument_exact : q11EdgeS000G018082P04U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P04LogArgument := by
  have hBridge1 : q11EdgeS000G018082P04U = N3.frac (13249749857704808179) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13249749857704808179 : Int) * (13249749857704808179 : Int) * (64025777174820692220250291926025000000 : Int) = (175555871291748584587332115375185296041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082P04U * q11EdgeS000G018082P04U) = N3.frac (175555871291748584587332115375185296041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04U ^ 2) = (q11EdgeS000G018082P04U * q11EdgeS000G018082P04U) := pow_two q11EdgeS000G018082P04U
  have hBridge8 : (q11EdgeS000G018082P04U ^ 2) = N3.frac (175555871291748584587332115375185296041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((175555871291748584587332115375185296041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P04U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P04LogArgument = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 = (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P04U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P04AtanArgument_exact : q11EdgeS000G018082P04U / q11EdgeS000G018082Y = q11EdgeS000G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P04U = N3.frac (13249749857704808179) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13249749857704808179 : Int) * 1600322182247321 * (259965838000000000 : Int) = (13249749857704808179 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P04U / q11EdgeS000G018082Y) = N3.frac (13249749857704808179) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P04AtanArgument = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13249749857704808179 : Int) * 259965838000000000 = (13249749857704808179 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P04U / q11EdgeS000G018082Y) = q11EdgeS000G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P04LogK : Int := 2
def q11EdgeS000G018082P04LogDown : Rat := ((23562290771 : Rat) / 34359738368)
def q11EdgeS000G018082P04LogUp : Rat := ((753993304673 : Rat) / 1099511627776)
def q11EdgeS000G018082P04LogY : Rat := ((-10797447597 : Rat) / 57922029139)
theorem q11EdgeS000G018082P04LogK_exact : logRed q11EdgeS000G018082P04LogArgument = q11EdgeS000G018082P04LogK := by
  have hBridge1 : q11EdgeS000G018082P04LogArgument = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2242746229252186663591179919904318439 : Int) * 175623453528675626831332115375185296041 + (6151879064180793023075484924649481542 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P04LogArgument.num = (175623453528675626831332115375185296041 : Int) ∧ q11EdgeS000G018082P04LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (-2242746229252186663591179919904318439) (6151879064180793023075484924649481542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 175623453528675626831332115375185296041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (175623453528675626831332115375185296041 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 175623453528675626831332115375185296041 = 127 := N3.log2 hInt5 hInt6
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
  have hInt21 : (175623453528675626831332115375185296041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P04LogArgument / pow2z (2 : Int)) = N3.frac (175623453528675626831332115375185296041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (175623453528675626831332115375185296041 : Int) * 3 ≤ (4 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497542074211104195030008324690844111877 rfl
  have hBridge42 : (q11EdgeS000G018082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256103108699282768881001167704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256103108699282768881001167704099999999 rfl
  have hInt45 : (2 : Int) * 256103108699282768881001167704100000000 ≤ (175623453528675626831332115375185296041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14664143187461342731994010717355888123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175623453528675626831332115375185296041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G018082P04LogDown_exact : rdn (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK) = q11EdgeS000G018082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogArgument = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175623453528675626831332115375185296041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK) = N3.frac (175623453528675626831332115375185296041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753993304672 : Int) * 256103108699282768881001167704100000000 ≤ (175623453528675626831332115375185296041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12183166042641221530183764105158434816 rfl
  have hInt18 : (175623453528675626831332115375185296041 : Int) * 1099511627776 < ((753993304672 : Int)+1) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243919942656641547350817403598941565183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK)) = N3.frac (753993304672) 1099511627776 := root129_rdn_cert (753993304672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P04LogDown = N3.frac (23562290771) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753993304672 : Int) * 34359738368 = (23562290771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK)) = q11EdgeS000G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P04LogUp_exact : rup (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK) = q11EdgeS000G018082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogArgument = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175623453528675626831332115375185296041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (175623453528675626831332115375185296041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK) = N3.frac (175623453528675626831332115375185296041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753993304673 : Int)-1) * 256103108699282768881001167704100000000 < (175623453528675626831332115375185296041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12183166042641221530183764105158434815 rfl
  have hInt18 : (175623453528675626831332115375185296041 : Int) * 1099511627776 ≤ (753993304673 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243919942656641547350817403598941565184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK)) = N3.frac (753993304673) 1099511627776 := root129_rup_cert (753993304673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P04LogUp = N3.frac (753993304673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753993304673 : Int) * 1099511627776 = (753993304673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P04LogArgument / pow2z q11EdgeS000G018082P04LogK)) = q11EdgeS000G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P04LogY_exact : logCoordinate q11EdgeS000G018082P04LogDown = q11EdgeS000G018082P04LogY := by
  have hBridge1 : q11EdgeS000G018082P04LogDown = N3.frac (23562290771) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((23562290771 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10797447597 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P04LogDown - (1 : Rat)) = N3.frac (-10797447597) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((23562290771 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (57922029139 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P04LogDown + (1 : Rat)) = N3.frac (57922029139) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10797447597 : Int) * 34359738368 * (57922029139 : Int) = (-10797447597 : Int) * 34359738368 * (57922029139 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P04LogDown - (1 : Rat)) / (q11EdgeS000G018082P04LogDown + (1 : Rat))) = N3.frac (-10797447597) (57922029139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P04LogDown = ((q11EdgeS000G018082P04LogDown - (1 : Rat)) / (q11EdgeS000G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P04LogDown = N3.frac (-10797447597) (57922029139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt23 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10797447597 : Int) * 57922029139 = (-10797447597 : Int) * 57922029139 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P04LogDown = q11EdgeS000G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P04LogH0 : Rat := ((165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572 : Rat) / 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385)
def q11EdgeS000G018082P04LogH1 : Rat := ((49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329 : Rat) / 146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555)
def q11EdgeS000G018082P04LogH2 : Rat := ((2981905035734215681336235852153974219650811310439146153674198405472 : Rat) / 14538625044839605979761208504283238737795920958833076003694865076985)
def q11EdgeS000G018082P04LogH3 : Rat := ((127254975423641282517521986909475708784839335 : Rat) / 866694012435140253502333873069666161819088157)
def q11EdgeS000G018082P04LogH4 : Rat := ((37953839926860465564212 : Rat) / 332141184498337343050779)
def q11EdgeS000G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P04LogP1 : Rat := ((116584874609961074409 : Rat) / 3354961459579165081321)
def q11EdgeS000G018082P04LogP2 : Rat := ((13592032987820346381808291226181634699281 : Rat) / 11255766395261561733796543806099560543105041)
def q11EdgeS000G018082P04LogP3 : Rat := ((1584625461579489662212944414878012431115821207351394379799929 : Rat) / 37762662454128846700678463647488931786482911581384612996610039161)
def q11EdgeS000G018082P04LogP4 : Rat := ((184743360741996492334281750298872868498460002019454593847686952780994899301916961 : Rat) / 126692277144699451572038561620268313217001454973215915753866651133595462727005559611681)
def q11EdgeS000G018082P04LogP5 : Rat := ((21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049 : Rat) / 425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601)
def q11EdgeS000G018082P04LogP6 : Rat := ((2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041 : Rat) / 1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921)
theorem q11EdgeS000G018082P04LogH6_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 6 0 = q11EdgeS000G018082P04LogH6 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P04LogH5_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 5 1 = q11EdgeS000G018082P04LogH5 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3354961459579165081321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH6)) = q11EdgeS000G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 5 0 q11EdgeS000G018082P04LogH6 q11EdgeS000G018082P04LogH5 q11EdgeS000G018082P04LogH6_exact hBridge32
theorem q11EdgeS000G018082P04LogH4_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 4 2 = q11EdgeS000G018082P04LogH4 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH4 = N3.frac (37953839926860465564212) (332141184498337343050779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36904576055370815894531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (1 : Int) * (36904576055370815894531 : Int) = (116584874609961074409 : Int) * 3354961459579165081321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH5) = N3.frac (116584874609961074409) (36904576055370815894531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36904576055370815894531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332141184498337343050779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36904576055370815894531 + (116584874609961074409 : Int) * 9) * (332141184498337343050779 : Int) = (37953839926860465564212 : Int) * 9 * 36904576055370815894531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH5)) = N3.frac (37953839926860465564212) (332141184498337343050779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332141184498337343050779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332141184498337343050779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37953839926860465564212 : Int) * 332141184498337343050779 = (37953839926860465564212 : Int) * 332141184498337343050779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH5)) = q11EdgeS000G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 4 1 q11EdgeS000G018082P04LogH5 q11EdgeS000G018082P04LogH4 q11EdgeS000G018082P04LogH5_exact hBridge32
theorem q11EdgeS000G018082P04LogH3_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 3 3 = q11EdgeS000G018082P04LogH3 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH3 = N3.frac (127254975423641282517521986909475708784839335) (866694012435140253502333873069666161819088157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH4 = N3.frac (37953839926860465564212) (332141184498337343050779) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332141184498337343050779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123813430347877179071761981867095165974155451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (37953839926860465564212 : Int) * (123813430347877179071761981867095165974155451 : Int) = (491649296537729063680000720340077544383412 : Int) * 3354961459579165081321 * 332141184498337343050779 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH4) = N3.frac (491649296537729063680000720340077544383412) (123813430347877179071761981867095165974155451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123813430347877179071761981867095165974155451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866694012435140253502333873069666161819088157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123813430347877179071761981867095165974155451 + (491649296537729063680000720340077544383412 : Int) * 7) * (866694012435140253502333873069666161819088157 : Int) = (127254975423641282517521986909475708784839335 : Int) * 7 * 123813430347877179071761981867095165974155451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH4)) = N3.frac (127254975423641282517521986909475708784839335) (866694012435140253502333873069666161819088157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866694012435140253502333873069666161819088157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866694012435140253502333873069666161819088157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127254975423641282517521986909475708784839335 : Int) * 866694012435140253502333873069666161819088157 = (127254975423641282517521986909475708784839335 : Int) * 866694012435140253502333873069666161819088157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH4)) = q11EdgeS000G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 3 2 q11EdgeS000G018082P04LogH4 q11EdgeS000G018082P04LogH3 q11EdgeS000G018082P04LogH4_exact hBridge32
theorem q11EdgeS000G018082P04LogH2_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 2 4 = q11EdgeS000G018082P04LogH2 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH2 = N3.frac (2981905035734215681336235852153974219650811310439146153674198405472) (14538625044839605979761208504283238737795920958833076003694865076985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH3 = N3.frac (127254975423641282517521986909475708784839335) (866694012435140253502333873069666161819088157) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866694012435140253502333873069666161819088157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2907725008967921195952241700856647747559184191766615200738973015397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (127254975423641282517521986909475708784839335 : Int) * (2907725008967921195952241700856647747559184191766615200738973015397 : Int) = (14836005353258897076798830259465294418325423734506190587045078015 : Int) * 3354961459579165081321 * 866694012435140253502333873069666161819088157 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH3) = N3.frac (14836005353258897076798830259465294418325423734506190587045078015) (2907725008967921195952241700856647747559184191766615200738973015397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2907725008967921195952241700856647747559184191766615200738973015397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14538625044839605979761208504283238737795920958833076003694865076985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2907725008967921195952241700856647747559184191766615200738973015397 + (14836005353258897076798830259465294418325423734506190587045078015 : Int) * 5) * (14538625044839605979761208504283238737795920958833076003694865076985 : Int) = (2981905035734215681336235852153974219650811310439146153674198405472 : Int) * 5 * 2907725008967921195952241700856647747559184191766615200738973015397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH3)) = N3.frac (2981905035734215681336235852153974219650811310439146153674198405472) (14538625044839605979761208504283238737795920958833076003694865076985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14538625044839605979761208504283238737795920958833076003694865076985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14538625044839605979761208504283238737795920958833076003694865076985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2981905035734215681336235852153974219650811310439146153674198405472 : Int) * 14538625044839605979761208504283238737795920958833076003694865076985 = (2981905035734215681336235852153974219650811310439146153674198405472 : Int) * 14538625044839605979761208504283238737795920958833076003694865076985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH3)) = q11EdgeS000G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 2 3 q11EdgeS000G018082P04LogH3 q11EdgeS000G018082P04LogH2 q11EdgeS000G018082P04LogH3_exact hBridge32
theorem q11EdgeS000G018082P04LogH1_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 1 5 = q11EdgeS000G018082P04LogH1 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH1 = N3.frac (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329) (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH2 = N3.frac (2981905035734215681336235852153974219650811310439146153674198405472) (14538625044839605979761208504283238737795920958833076003694865076985) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14538625044839605979761208504283238737795920958833076003694865076985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (2981905035734215681336235852153974219650811310439146153674198405472 : Int) * (48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185 : Int) = (347645024689885032079458943608440102160901952542818966717681883660647912871535744766048 : Int) * 3354961459579165081321 * 14538625044839605979761208504283238737795920958833076003694865076985 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH2) = N3.frac (347645024689885032079458943608440102160901952542818966717681883660647912871535744766048) (48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185 + (347645024689885032079458943608440102160901952542818966717681883660647912871535744766048 : Int) * 3) * (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 : Int) = (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329 : Int) * 3 * 48776526700709288855234846223803300588545560164688127565238660686434253149897140450497185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH2)) = N3.frac (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329) (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329 : Int) * 146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 = (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329 : Int) * 146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH2)) = q11EdgeS000G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 1 4 q11EdgeS000G018082P04LogH2 q11EdgeS000G018082P04LogH1 q11EdgeS000G018082P04LogH2_exact hBridge32
theorem q11EdgeS000G018082P04LogH0_exact : hsum (q11EdgeS000G018082P04LogY ^ 2) 0 6 = q11EdgeS000G018082P04LogH0 := by
  have hBridge1 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt2 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge6 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge8 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P04LogH0 = N3.frac (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572) (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P04LogH1 = N3.frac (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329) (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555) := rfl
  have hInt19 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116584874609961074409 : Int) * (49819461774778943951473223054628620895028266022316584465391706337416196888511747684795329 : Int) * (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) = (1936065234716117329685946151769590658878673374087882845801514025214064291471510627488987851363207716701545187 : Int) * 3354961459579165081321 * 146329580102127866565704538671409901765636680494064382695715982059302759449691421351491555 := rfl
  have hBridge23 : ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH1) = N3.frac (1936065234716117329685946151769590658878673374087882845801514025214064291471510627488987851363207716701545187) (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 + (1936065234716117329685946151769590658878673374087882845801514025214064291471510627488987851363207716701545187 : Int) * 1) * (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) = (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572 : Int) * 1 * 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH1)) = N3.frac (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572) (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572 : Int) * 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 = (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572 : Int) * 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P04LogY ^ 2) * q11EdgeS000G018082P04LogH1)) = q11EdgeS000G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 0 5 q11EdgeS000G018082P04LogH1 q11EdgeS000G018082P04LogH0 q11EdgeS000G018082P04LogH1_exact hBridge32
theorem q11EdgeS000G018082P04LogP0_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P04LogP0 := by
  have hBridge1 : q11EdgeS000G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P04LogP1_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P04LogP1 := by
  have hBridge1 : q11EdgeS000G018082P04LogP1 = N3.frac (116584874609961074409) (3354961459579165081321) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116584874609961074409 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 1 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP0 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116584874609961074409 : Int) * 3354961459579165081321 = (116584874609961074409 : Int) * 3354961459579165081321 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP0 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 0 q11EdgeS000G018082P04LogP0 q11EdgeS000G018082P04LogP1 q11EdgeS000G018082P04LogP0_exact hBridge19
theorem q11EdgeS000G018082P04LogP2_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P04LogP2 := by
  have hBridge1 : q11EdgeS000G018082P04LogP2 = N3.frac (13592032987820346381808291226181634699281) (11255766395261561733796543806099560543105041) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP1 = N3.frac (116584874609961074409) (3354961459579165081321) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11255766395261561733796543806099560543105041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116584874609961074409 : Int) * (116584874609961074409 : Int) * (11255766395261561733796543806099560543105041 : Int) = (13592032987820346381808291226181634699281 : Int) * 3354961459579165081321 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP1 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (13592032987820346381808291226181634699281) (11255766395261561733796543806099560543105041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11255766395261561733796543806099560543105041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11255766395261561733796543806099560543105041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13592032987820346381808291226181634699281 : Int) * 11255766395261561733796543806099560543105041 = (13592032987820346381808291226181634699281 : Int) * 11255766395261561733796543806099560543105041 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP1 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 1 q11EdgeS000G018082P04LogP1 q11EdgeS000G018082P04LogP2 q11EdgeS000G018082P04LogP1_exact hBridge19
theorem q11EdgeS000G018082P04LogP3_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P04LogP3 := by
  have hBridge1 : q11EdgeS000G018082P04LogP3 = N3.frac (1584625461579489662212944414878012431115821207351394379799929) (37762662454128846700678463647488931786482911581384612996610039161) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP2 = N3.frac (13592032987820346381808291226181634699281) (11255766395261561733796543806099560543105041) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (11255766395261561733796543806099560543105041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37762662454128846700678463647488931786482911581384612996610039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13592032987820346381808291226181634699281 : Int) * (116584874609961074409 : Int) * (37762662454128846700678463647488931786482911581384612996610039161 : Int) = (1584625461579489662212944414878012431115821207351394379799929 : Int) * 11255766395261561733796543806099560543105041 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP2 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (1584625461579489662212944414878012431115821207351394379799929) (37762662454128846700678463647488931786482911581384612996610039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37762662454128846700678463647488931786482911581384612996610039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37762662454128846700678463647488931786482911581384612996610039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1584625461579489662212944414878012431115821207351394379799929 : Int) * 37762662454128846700678463647488931786482911581384612996610039161 = (1584625461579489662212944414878012431115821207351394379799929 : Int) * 37762662454128846700678463647488931786482911581384612996610039161 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP2 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 2 q11EdgeS000G018082P04LogP2 q11EdgeS000G018082P04LogP3 q11EdgeS000G018082P04LogP2_exact hBridge19
theorem q11EdgeS000G018082P04LogP4_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P04LogP4 := by
  have hBridge1 : q11EdgeS000G018082P04LogP4 = N3.frac (184743360741996492334281750298872868498460002019454593847686952780994899301916961) (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP3 = N3.frac (1584625461579489662212944414878012431115821207351394379799929) (37762662454128846700678463647488931786482911581384612996610039161) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (37762662454128846700678463647488931786482911581384612996610039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1584625461579489662212944414878012431115821207351394379799929 : Int) * (116584874609961074409 : Int) * (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 : Int) = (184743360741996492334281750298872868498460002019454593847686952780994899301916961 : Int) * 37762662454128846700678463647488931786482911581384612996610039161 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP3 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (184743360741996492334281750298872868498460002019454593847686952780994899301916961) (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184743360741996492334281750298872868498460002019454593847686952780994899301916961 : Int) * 126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 = (184743360741996492334281750298872868498460002019454593847686952780994899301916961 : Int) * 126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP3 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 3 q11EdgeS000G018082P04LogP3 q11EdgeS000G018082P04LogP4 q11EdgeS000G018082P04LogP3_exact hBridge19
theorem q11EdgeS000G018082P04LogP5_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P04LogP5 := by
  have hBridge1 : q11EdgeS000G018082P04LogP5 = N3.frac (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049) (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP4 = N3.frac (184743360741996492334281750298872868498460002019454593847686952780994899301916961) (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184743360741996492334281750298872868498460002019454593847686952780994899301916961 : Int) * (116584874609961074409 : Int) * (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 : Int) = (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049 : Int) * 126692277144699451572038561620268313217001454973215915753866651133595462727005559611681 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP4 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049) (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049 : Int) * 425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 = (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049 : Int) * 425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP4 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 4 q11EdgeS000G018082P04LogP4 q11EdgeS000G018082P04LogP5 q11EdgeS000G018082P04LogP4_exact hBridge19
theorem q11EdgeS000G018082P04LogP6_exact : (q11EdgeS000G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P04LogP6 := by
  have hBridge1 : q11EdgeS000G018082P04LogP6 = N3.frac (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041) (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921) := rfl
  have hBridge2 : q11EdgeS000G018082P04LogP5 = N3.frac (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049) (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601) := rfl
  have hBridge3 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hInt4 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge8 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge10 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge9.trans hBridge8
  have hInt11 : (425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21538281547128466375351855651021384511533080260498292766152592364942094947543576110793947604860151049 : Int) * (116584874609961074409 : Int) * (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 : Int) = (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041 : Int) * 425047707046788969157878863851620598912530752128227421428951460503091101570353443981319560557897339546510601 * 3354961459579165081321 := rfl
  have hBridge15 : (q11EdgeS000G018082P04LogP5 * (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041) (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041 : Int) * 1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 = (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041 : Int) * 1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 := rfl
  have hBridge19 : (q11EdgeS000G018082P04LogP5 * (q11EdgeS000G018082P04LogY ^ 2)) = q11EdgeS000G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04LogY ^ 2) 5 q11EdgeS000G018082P04LogP5 q11EdgeS000G018082P04LogP6 q11EdgeS000G018082P04LogP5_exact hBridge19
def q11EdgeS000G018082P04LogPositive : QI := ⟨((138683664305 : Rat) / 137438953472), ((554734657969 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P04LogPositive_exact : logPos q11EdgeS000G018082P04LogArgument q11EdgeS000G018082P04LogK = q11EdgeS000G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P04LogArgument q11EdgeS000G018082P04LogK q11EdgeS000G018082P04LogDown q11EdgeS000G018082P04LogUp q11EdgeS000G018082P04LogY q11EdgeS000G018082P04LogH0 q11EdgeS000G018082P04LogP6 q11EdgeS000G018082P04LogPositive
    q11EdgeS000G018082P04LogDown_exact q11EdgeS000G018082P04LogUp_exact q11EdgeS000G018082P04LogY_exact q11EdgeS000G018082P04LogH0_exact q11EdgeS000G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04LogDown = N3.frac (23562290771) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G018082P04LogUp = N3.frac (753993304673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P04LogY = N3.frac (-10797447597) (57922029139) := rfl
  have hBridge7 : q11EdgeS000G018082P04LogH0 = N3.frac (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572) (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385) := rfl
  have hBridge8 : q11EdgeS000G018082P04LogP6 = N3.frac (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041) (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (23562290771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23562290770 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (57922029139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57922029138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10797447597 : Int) * 1 < (0 : Int) * 57922029139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10797447596 rfl
  have hBridge16 : q11EdgeS000G018082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G018082P04LogY) = N3.frac (10797447597) (57922029139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10797447597) (57922029139))
  have hInt18 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10797447597 : Int) * (165579432447729870455469308734643521240203012943455440095947826318904138396057586560297018666153683442108126572 : Int) * (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) = (-1787835244995364717854528383104127799066648481898472838540569306724424844797867422279098539803125234514689079869013247484 : Int) * 57922029139 * 163643367213013753125783362582873930581324339569367557250146312293690074104586075932808030814790475725406581385 := rfl
  have hBridge22 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0) = N3.frac (-1787835244995364717854528383104127799066648481898472838540569306724424844797867422279098539803125234514689079869013247484) (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1787835244995364717854528383104127799066648481898472838540569306724424844797867422279098539803125234514689079869013247484 : Int) * (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) = (-3575670489990729435709056766208255598133296963796945677081138613448849689595734844558197079606250469029378159738026494968 : Int) * 1 * 9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) = N3.frac (-3575670489990729435709056766208255598133296963796945677081138613448849689595734844558197079606250469029378159738026494968) (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82597895282278884647990887065684054917403162911834336447077232809438026685224350472124101709230554669940850099483510180328505344629643874019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10797447597 : Int) * (2511037853486010667593650915798563832891517563891509926795779702992803984916094889661292601361164400743582750038068405041 : Int) * (82597895282278884647990887065684054917403162911834336447077232809438026685224350472124101709230554669940850099483510180328505344629643874019 : Int) = (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 57922029139 * 1426018675624472491048081392487144077112528916989299822103340985121112206780424658978107864820715473552582201077151220489953583921 := rfl
  have hBridge32 : ((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) = N3.frac (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477) (82597895282278884647990887065684054917403162911834336447077232809438026685224350472124101709230554669940850099483510180328505344629643874019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (57922029139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10797447597 : Int) * (-10797447597 : Int) * (3354961459579165081321 : Int) = (116584874609961074409 : Int) * 57922029139 * 57922029139 := rfl
  have hBridge37 : (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) = N3.frac (116584874609961074409) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G018082P04LogY ^ 2) = (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogY) := pow_two q11EdgeS000G018082P04LogY
  have hBridge39 : (q11EdgeS000G018082P04LogY ^ 2) = N3.frac (116584874609961074409) (3354961459579165081321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3354961459579165081321 - (116584874609961074409 : Int) * 1) * (3354961459579165081321 : Int) = (3238376584969204006912 : Int) * 1 * 3354961459579165081321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2)) = N3.frac (3238376584969204006912) (3354961459579165081321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (82597895282278884647990887065684054917403162911834336447077232809438026685224350472124101709230554669940850099483510180328505344629643874019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3354961459579165081321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79727619310244591441795668298791838643495844721531029992500938191201116805126998118725768636407295143112437398915005622830104193903066349568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3238376584969204006912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 3354961459579165081321 * (79727619310244591441795668298791838643495844721531029992500938191201116805126998118725768636407295143112437398915005622830104193903066349568 : Int) = (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 82597895282278884647990887065684054917403162911834336447077232809438026685224350472124101709230554669940850099483510180328505344629643874019 * (3238376584969204006912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))) = N3.frac (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477) (79727619310244591441795668298791838643495844721531029992500938191201116805126998118725768636407295143112437398915005622830104193903066349568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (79727619310244591441795668298791838643495844721531029992500938191201116805126998118725768636407295143112437398915005622830104193903066349568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * (39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 : Int) = (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 1 * 79727619310244591441795668298791838643495844721531029992500938191201116805126998118725768636407295143112437398915005622830104193903066349568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2)))) = N3.frac (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477) (39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G018082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G018082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G018082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753993304673 : Int) * 34359738368 - (23562290771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753993304672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23562290771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (753993304672 : Int) = (1 : Int) * 1099511627776 * (23562290771 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) / q11EdgeS000G018082P04LogDown) = N3.frac (1) (753993304672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3575670489990729435709056766208255598133296963796945677081138613448849689595734844558197079606250469029378159738026494968 : Int) * 39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 - (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515) * (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) = (-5789683805614097234270823236650521218569174934021151592629010116508963276179297240463129958316445791291533660053430516133019993259756035153053 : Int) * 9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 * 39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) = N3.frac (-5789683805614097234270823236650521218569174934021151592629010116508963276179297240463129958316445791291533660053430516133019993259756035153053) (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G018082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5789683805614097234270823236650521218569174934021151592629010116508963276179297240463129958316445791291533660053430516133019993259756035153053 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) * (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Int) = (1476913584840983244562744785035536135604785803380588261720306978520077867997410715870597258083010041265601094299016274937203817294901532956675413040901638131 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogK : Rat) * L2.lo)) = N3.frac (1476913584840983244562744785035536135604785803380588261720306978520077867997410715870597258083010041265601094299016274937203817294901532956675413040901638131) (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3575670489990729435709056766208255598133296963796945677081138613448849689595734844558197079606250469029378159738026494968 : Int) * 39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 + (27112799637098563955925431853246052393505625881923677827782737463821025095224313012997303942480983487930742577569193358531568136477 : Int) * 9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515) * (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) = (-5789683784737241513704928990587938691569714591021819663547778189116255429037107917140408938308521755581176374346758731404741107190448570065763 : Int) * 9478555884116259828559376259726626109494931605746838362844225412688510398120904023713773366947503847146672169604344977515 * 39863809655122295720897834149395919321747922360765514996250469095600558402563499059362884318203647571556218699457502811415052096951533174784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) = N3.frac (-5789683784737241513704928990587938691569714591021819663547778189116255429037107917140408938308521755581176374346758731404741107190448570065763) (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753993304672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5789683784737241513704928990587938691569714591021819663547778189116255429037107917140408938308521755581176374346758731404741107190448570065763 : Int) * 753993304672 + (1 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) * (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) = (-5789683784716886469937135139675188147654872260501469440385558470904348364192133289342966326990619023043278706160594161462899093721484179891043 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 * 753993304672 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) / q11EdgeS000G018082P04LogDown)) = N3.frac (-5789683784716886469937135139675188147654872260501469440385558470904348364192133289342966326990619023043278706160594161462899093721484179891043) (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G018082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5789683784716886469937135139675188147654872260501469440385558470904348364192133289342966326990619023043278706160594161462899093721484179891043 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840) * (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Int) = (1476913586833896563612998007540130675115454939982486169942619671717557531706505413090806004163008120806231852090330701674056385724548419060000264087907547149 : Int) * 15347566717222083852545666147517428938872950108894723273556430601806214984986947137854710462508404315049144199291138582394795057326340272291840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) / q11EdgeS000G018082P04LogDown)) + ((q11EdgeS000G018082P04LogK : Rat) * L2.hi)) = N3.frac (1476913586833896563612998007540130675115454939982486169942619671717557531706505413090806004163008120806231852090330701674056385724548419060000264087907547149) (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109469314440 : Int) * 1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 ≤ (1476913584840983244562744785035536135604785803380588261720306978520077867997410715870597258083010041265601094299016274937203817294901532956675413040901638131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243471739717708409280157747386829475699521419473599147025032961675764834959936148660451115621470120724373456066822283735551074985708517878898208120720326656 rfl
  have hInt115 : (1476913584840983244562744785035536135604785803380588261720306978520077867997410715870597258083010041265601094299016274937203817294901532956675413040901638131 : Int) * 1099511627776 < ((1109469314440 : Int)+1) * 1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220186280036900112424102711322642125679200781768344524540636155470366202274079043166818482624952104755624579296483626603308011749667866121101791879279673343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogK : Rat) * L2.lo))) = N3.frac (1109469314440) 1099511627776 := root129_rdn_cert (1109469314440 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109469315938 : Int)-1) * 1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 < (1476913586833896563612998007540130675115454939982486169942619671717557531706505413090806004163008120806231852090330701674056385724548419060000264087907547149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378783612483502439018508835564811115869656520768406594045711859361386371560774708168410091400245406067834373266938027470974108483642370285103123592458010623 rfl
  have hInt119 : (1476913586833896563612998007540130675115454939982486169942619671717557531706505413090806004163008120806231852090330701674056385724548419060000264087907547149 : Int) * 1099511627776 ≤ (1109469315938 : Int) * 1463658019754608521704260458709471601378722201241943671565669117146131037234015191827269598246422225479998035363305910338859086735376384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84874407271106082685751623144660485509065680473537077519957257784744665673240483658859506846176819412163662096367882867884978251734013714896876407541989376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) / q11EdgeS000G018082P04LogDown)) + ((q11EdgeS000G018082P04LogK : Rat) * L2.hi))) = N3.frac (1109469315938) 1099511627776 := root129_rup_cert (1109469315938 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G018082P04LogPositive.lo = N3.frac (138683664305) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G018082P04LogPositive.hi = N3.frac (554734657969) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109469314440 : Int) * 137438953472 = (138683664305 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogK : Rat) * L2.lo))) = q11EdgeS000G018082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109469315938 : Int) * 549755813888 = (554734657969 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G018082P04LogY * q11EdgeS000G018082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G018082P04LogY) * q11EdgeS000G018082P04LogP6) / ((1 : Rat) - (q11EdgeS000G018082P04LogY ^ 2))))) + ((q11EdgeS000G018082P04LogUp - q11EdgeS000G018082P04LogDown) / q11EdgeS000G018082P04LogDown)) + ((q11EdgeS000G018082P04LogK : Rat) * L2.hi))) = q11EdgeS000G018082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G018082P04LogValue : QI := ⟨((138683664305 : Rat) / 137438953472), ((554734657969 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P04LogValue_exact : logI q11EdgeS000G018082P04LogArgument = q11EdgeS000G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P04LogArgument q11EdgeS000G018082P04LogK q11EdgeS000G018082P04LogPositive q11EdgeS000G018082P04LogValue q11EdgeS000G018082P04LogK_exact q11EdgeS000G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04LogArgument = N3.frac (175623453528675626831332115375185296041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (175623453528675626831332115375185296041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175623453528675626831332115375185296040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P04LogPositive.lo = N3.frac (138683664305) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G018082P04LogPositive.hi = N3.frac (554734657969) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G018082P04LogValue.lo = N3.frac (138683664305) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G018082P04LogValue.hi = N3.frac (554734657969) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138683664305 : Int) * 137438953472 = (138683664305 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G018082P04LogPositive.lo = q11EdgeS000G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554734657969 : Int) * 549755813888 = (554734657969 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G018082P04LogPositive.hi = q11EdgeS000G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P04AtanMagnitude : Rat := ((13249749857704808179 : Rat) / 259965838000000000)
def q11EdgeS000G018082P04AtanReduced : Rat := ((259965838000000000 : Rat) / 13249749857704808179)
def q11EdgeS000G018082P04AtanRatio : Rat := ((259965838000000000 : Rat) / 13249749857704808179)
def q11EdgeS000G018082P04AtanDown : Rat := ((21572894943 : Rat) / 1099511627776)
def q11EdgeS000G018082P04AtanUp : Rat := ((674152967 : Rat) / 34359738368)
def q11EdgeS000G018082P04AtanIndex : Nat := 0
theorem q11EdgeS000G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P04AtanArgument = q11EdgeS000G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P04AtanArgument = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (13249749857704808179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13249749857704808179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P04AtanMagnitude = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13249749857704808179 : Int) * 259965838000000000 = (13249749857704808179 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P04AtanArgument = q11EdgeS000G018082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P04AtanMagnitude = q11EdgeS000G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P04AtanMagnitude = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (13249749857704808179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989784019704808178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (13249749857704808179 : Int) = (259965838000000000 : Int) * 1 * (13249749857704808179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P04AtanMagnitude) = N3.frac (259965838000000000) (13249749857704808179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P04AtanReduced = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hInt14 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 13249749857704808179 = (259965838000000000 : Int) * 13249749857704808179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P04AtanMagnitude) = q11EdgeS000G018082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P04AtanIndex_exact : atIdx q11EdgeS000G018082P04AtanReduced = q11EdgeS000G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P04AtanReduced = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13249749857704808179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13249749857704808178 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 13249749857704808179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11170023153704808178 rfl
  have hBridge13 : q11EdgeS000G018082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P04AtanIndex]
theorem q11EdgeS000G018082P04AtanRatio_exact : (q11EdgeS000G018082P04AtanReduced - (q11EdgeS000G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P04AtanReduced * ((q11EdgeS000G018082P04AtanIndex : Rat) / 4)) = q11EdgeS000G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P04AtanReduced = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 13249749857704808179) * (13249749857704808179 : Int) = (259965838000000000 : Int) * 13249749857704808179 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P04AtanReduced - ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (13249749857704808179) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13249749857704808179 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P04AtanReduced * ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P04AtanReduced * ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (13249749857704808179 : Int) = (259965838000000000 : Int) * 13249749857704808179 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P04AtanReduced - ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P04AtanReduced * ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (13249749857704808179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P04AtanRatio = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hInt35 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13249749857704808179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 13249749857704808179 = (259965838000000000 : Int) * 13249749857704808179 := rfl
  have hBridge38 : ((q11EdgeS000G018082P04AtanReduced - ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P04AtanReduced * ((q11EdgeS000G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P04AtanDown_exact : rdn q11EdgeS000G018082P04AtanRatio = q11EdgeS000G018082P04AtanDown := by
  have hBridge1 : q11EdgeS000G018082P04AtanRatio = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hInt2 : 0 < (13249749857704808179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21572894943 : Int) * 13249749857704808179 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4236890336465861203 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((21572894943 : Int)+1) * 13249749857704808179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9012859521238946975 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P04AtanRatio) = N3.frac (21572894943) 1099511627776 := root129_rdn_cert (21572894943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21572894943 : Int) * 1099511627776 = (21572894943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P04AtanRatio) = q11EdgeS000G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P04AtanUp_exact : rup q11EdgeS000G018082P04AtanRatio = q11EdgeS000G018082P04AtanUp := by
  have hBridge1 : q11EdgeS000G018082P04AtanRatio = N3.frac (259965838000000000) (13249749857704808179) := rfl
  have hInt2 : 0 < (13249749857704808179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21572894944 : Int)-1) * 13249749857704808179 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4236890336465861202 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (21572894944 : Int) * 13249749857704808179 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9012859521238946976 rfl
  have hBridge5 : (rup q11EdgeS000G018082P04AtanRatio) = N3.frac (21572894944) 1099511627776 := root129_rup_cert (21572894944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P04AtanUp = N3.frac (674152967) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21572894944 : Int) * 34359738368 = (674152967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P04AtanRatio) = q11EdgeS000G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P04AtanH0 : Rat := ((994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G018082P04AtanH1 : Rat := ((822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G018082P04AtanH2 : Rat := ((136009825948068671780573513083311100425740270405970943878020456128989971357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G018082P04AtanH3 : Rat := ((16071705985193069436155020894759258159797181550471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G018082P04AtanH4 : Rat := ((13293995507594925487008695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P04AtanP1 : Rat := ((465389796221714973249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G018082P04AtanP2 : Rat := ((216587662427289388390152663770804785616001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G018082P04AtanP3 : Rat := ((100797688081173801076987825755655698956624514235848841701357249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G018082P04AtanP4 : Rat := ((46910215515717463440242439969212154760574772033443189711369788649855262109027232001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G018082P04AtanP5 : Rat := ((21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G018082P04AtanP6 : Rat := ((10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G018082P04AtanH6_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 6 0 = q11EdgeS000G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P04AtanH5_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 5 1 = q11EdgeS000G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-465389796221714973249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH6)) = q11EdgeS000G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 5 0 q11EdgeS000G018082P04AtanH6 q11EdgeS000G018082P04AtanH5 q11EdgeS000G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_614b776e2b13a00e : q11EdgeS000G018082P04AtanH4 = N3.frac (13293995507594925487008695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanH4_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 4 2 = q11EdgeS000G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH4 = N3.frac (13293995507594925487008695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_614b776e2b13a00e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465389796221714973249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-465389796221714973249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH5) = N3.frac (-465389796221714973249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-465389796221714973249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293995507594925487008695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH5)) = N3.frac (13293995507594925487008695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293995507594925487008695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293995507594925487008695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH5)) = q11EdgeS000G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 4 1 q11EdgeS000G018082P04AtanH5 q11EdgeS000G018082P04AtanH4 q11EdgeS000G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_786e3935e0f94232 : q11EdgeS000G018082P04AtanH3 = N3.frac (16071705985193069436155020894759258159797181550471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanH3_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 3 3 = q11EdgeS000G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH3 = N3.frac (16071705985193069436155020894759258159797181550471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_786e3935e0f94232
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH4 = N3.frac (13293995507594925487008695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_614b776e2b13a00e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465389796221714973249 : Int) * (13293995507594925487008695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-687432206694666297930323588550722345439488895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH4) = N3.frac (-687432206694666297930323588550722345439488895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-687432206694666297930323588550722345439488895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071705985193069436155020894759258159797181550471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH4)) = N3.frac (16071705985193069436155020894759258159797181550471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071705985193069436155020894759258159797181550471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071705985193069436155020894759258159797181550471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH4)) = q11EdgeS000G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 3 2 q11EdgeS000G018082P04AtanH4 q11EdgeS000G018082P04AtanH3 q11EdgeS000G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4abf4bbd1b5318bd : q11EdgeS000G018082P04AtanH2 = N3.frac (136009825948068671780573513083311100425740270405970943878020456128989971357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanH2_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 2 4 = q11EdgeS000G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH2 = N3.frac (136009825948068671780573513083311100425740270405970943878020456128989971357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4abf4bbd1b5318bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH3 = N3.frac (16071705985193069436155020894759258159797181550471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_786e3935e0f94232
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-465389796221714973249 : Int) * (16071705985193069436155020894759258159797181550471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7479607973384319468078894778725058595197930690343179468644274108350279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH3) = N3.frac (-7479607973384319468078894778725058595197930690343179468644274108350279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7479607973384319468078894778725058595197930690343179468644274108350279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136009825948068671780573513083311100425740270405970943878020456128989971357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH3)) = N3.frac (136009825948068671780573513083311100425740270405970943878020456128989971357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136009825948068671780573513083311100425740270405970943878020456128989971357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136009825948068671780573513083311100425740270405970943878020456128989971357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH3)) = q11EdgeS000G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 2 3 q11EdgeS000G018082P04AtanH3 q11EdgeS000G018082P04AtanH2 q11EdgeS000G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac977495a7837f8b : q11EdgeS000G018082P04AtanH1 = N3.frac (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanH1_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 1 5 = q11EdgeS000G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH1 = N3.frac (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac977495a7837f8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH2 = N3.frac (136009825948068671780573513083311100425740270405970943878020456128989971357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4abf4bbd1b5318bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-465389796221714973249 : Int) * (136009825948068671780573513083311100425740270405970943878020456128989971357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-63297585182122600675629255643890301682815049732457411317401263153484178205593862764806531228893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH2) = N3.frac (-63297585182122600675629255643890301682815049732457411317401263153484178205593862764806531228893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-63297585182122600675629255643890301682815049732457411317401263153484178205593862764806531228893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH2)) = N3.frac (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH2)) = q11EdgeS000G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 1 4 q11EdgeS000G018082P04AtanH2 q11EdgeS000G018082P04AtanH1 q11EdgeS000G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3f83b52b0a1ac81 : q11EdgeS000G018082P04AtanH0 = N3.frac (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanH0_exact : hsum (-q11EdgeS000G018082P04AtanDown ^ 2) 0 6 = q11EdgeS000G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge8 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (-465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P04AtanH0 = N3.frac (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f83b52b0a1ac81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P04AtanH1 = N3.frac (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac977495a7837f8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-465389796221714973249 : Int) * (822165116074004013920056469108345893216992795958113944195658815222094141890929830170545983876895081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-127542418610094455219348340105805780271540121880553613780683996187882153475437508192164052739028735594327884731031562723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH1) = N3.frac (-127542418610094455219348340105805780271540121880553613780683996187882153475437508192164052739028735594327884731031562723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-127542418610094455219348340105805780271540121880553613780683996187882153475437508192164052739028735594327884731031562723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH1)) = N3.frac (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P04AtanDown ^ 2)) * q11EdgeS000G018082P04AtanH1)) = q11EdgeS000G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P04AtanDown ^ 2) 0 5 q11EdgeS000G018082P04AtanH1 q11EdgeS000G018082P04AtanH0 q11EdgeS000G018082P04AtanH1_exact hBridge33
theorem q11EdgeS000G018082P04AtanP0_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e82216979f821868 : q11EdgeS000G018082P04AtanP1 = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP1_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP1 = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e82216979f821868
  have hBridge2 : q11EdgeS000G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP0 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465389796221714973249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (465389796221714973249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP0 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 0 q11EdgeS000G018082P04AtanP0 q11EdgeS000G018082P04AtanP1 q11EdgeS000G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd8871410acaf4af : q11EdgeS000G018082P04AtanP2 = N3.frac (216587662427289388390152663770804785616001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP2_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP2 = N3.frac (216587662427289388390152663770804785616001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd8871410acaf4af
  have hBridge2 : q11EdgeS000G018082P04AtanP1 = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e82216979f821868
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465389796221714973249 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (216587662427289388390152663770804785616001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP1 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (216587662427289388390152663770804785616001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216587662427289388390152663770804785616001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (216587662427289388390152663770804785616001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP1 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 1 q11EdgeS000G018082P04AtanP1 q11EdgeS000G018082P04AtanP2 q11EdgeS000G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_28619fa7671f3ec0 : q11EdgeS000G018082P04AtanP3 = N3.frac (100797688081173801076987825755655698956624514235848841701357249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP3_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP3 = N3.frac (100797688081173801076987825755655698956624514235848841701357249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28619fa7671f3ec0
  have hBridge2 : q11EdgeS000G018082P04AtanP2 = N3.frac (216587662427289388390152663770804785616001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd8871410acaf4af
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216587662427289388390152663770804785616001 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (100797688081173801076987825755655698956624514235848841701357249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP2 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (100797688081173801076987825755655698956624514235848841701357249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100797688081173801076987825755655698956624514235848841701357249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (100797688081173801076987825755655698956624514235848841701357249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP2 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 2 q11EdgeS000G018082P04AtanP2 q11EdgeS000G018082P04AtanP3 q11EdgeS000G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4a62ba84a0e7639 : q11EdgeS000G018082P04AtanP4 = N3.frac (46910215515717463440242439969212154760574772033443189711369788649855262109027232001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP4_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP4 = N3.frac (46910215515717463440242439969212154760574772033443189711369788649855262109027232001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4a62ba84a0e7639
  have hBridge2 : q11EdgeS000G018082P04AtanP3 = N3.frac (100797688081173801076987825755655698956624514235848841701357249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28619fa7671f3ec0
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100797688081173801076987825755655698956624514235848841701357249 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (46910215515717463440242439969212154760574772033443189711369788649855262109027232001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP3 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (46910215515717463440242439969212154760574772033443189711369788649855262109027232001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46910215515717463440242439969212154760574772033443189711369788649855262109027232001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (46910215515717463440242439969212154760574772033443189711369788649855262109027232001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP3 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 3 q11EdgeS000G018082P04AtanP3 q11EdgeS000G018082P04AtanP4 q11EdgeS000G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce8365d1f436477d : q11EdgeS000G018082P04AtanP5 = N3.frac (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP5_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP5 = N3.frac (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce8365d1f436477d
  have hBridge2 : q11EdgeS000G018082P04AtanP4 = N3.frac (46910215515717463440242439969212154760574772033443189711369788649855262109027232001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4a62ba84a0e7639
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46910215515717463440242439969212154760574772033443189711369788649855262109027232001 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP4 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP4 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 4 q11EdgeS000G018082P04AtanP4 q11EdgeS000G018082P04AtanP5 q11EdgeS000G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_305d6e69da57a46a : q11EdgeS000G018082P04AtanP6 = N3.frac (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanP6_exact : (q11EdgeS000G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P04AtanP6 = N3.frac (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_305d6e69da57a46a
  have hBridge2 : q11EdgeS000G018082P04AtanP5 = N3.frac (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce8365d1f436477d
  have hBridge3 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21572894943 : Int) * (21572894943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (465389796221714973249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P04AtanDown ^ 2) = (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanDown) := pow_two q11EdgeS000G018082P04AtanDown
  have hBridge10 : (q11EdgeS000G018082P04AtanDown ^ 2) = N3.frac (465389796221714973249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21831535639576482282264009473509379072592683275737114818622814960536840584096156525614917860514231741249 : Int) * (465389796221714973249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P04AtanP5 * (q11EdgeS000G018082P04AtanDown ^ 2)) = N3.frac (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P04AtanP5 * (q11EdgeS000G018082P04AtanDown ^ 2)) = q11EdgeS000G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P04AtanDown ^ 2) 5 q11EdgeS000G018082P04AtanP5 q11EdgeS000G018082P04AtanP6 q11EdgeS000G018082P04AtanP5_exact hBridge19
def q11EdgeS000G018082P04AtanSeries : QI := ⟨((337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Rat) / (5005 * 2 ^ 520)), ((337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G018082P04AtanShifted : QI := ⟨((337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Rat) / (5005 * 2 ^ 520)), ((337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G018082P04AtanPositive : QI := ⟨((508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G018082P04AtanValue : QI := ⟨((1705538698839 : Rat) / 1099511627776), ((1705538698841 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_723ed841c58371cb : q11EdgeS000G018082P04AtanSeries.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1460d71f46912ca3 : q11EdgeS000G018082P04AtanSeries.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanSeries_exact : atser q11EdgeS000G018082P04AtanRatio = q11EdgeS000G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P04AtanRatio q11EdgeS000G018082P04AtanDown q11EdgeS000G018082P04AtanUp q11EdgeS000G018082P04AtanH0 q11EdgeS000G018082P04AtanP6 q11EdgeS000G018082P04AtanSeries
    q11EdgeS000G018082P04AtanDown_exact q11EdgeS000G018082P04AtanUp_exact q11EdgeS000G018082P04AtanH0_exact q11EdgeS000G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04AtanDown = N3.frac (21572894943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P04AtanUp = N3.frac (674152967) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G018082P04AtanH0 = N3.frac (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f83b52b0a1ac81
  have hBridge7 : q11EdgeS000G018082P04AtanP6 = N3.frac (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_305d6e69da57a46a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21572894943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21572894943 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21572894943 : Int) * (994038660644849712562309532881053765836665190117370498826023168271961452323008422424221296960114036367228393324776753387037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21444291595371771483130450894290377005528900643867155610581302643615035263509963998661891417903745367849899497282091379747168619053891 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) = N3.frac (21444291595371771483130450894290377005528900643867155610581302643615035263509963998661891417903745367849899497282091379747168619053891) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21572894943 : Int) * (10160173922509606956053751661920284658255192616018394816620632958197387195913533730621852276581903061875842099098808724848001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) = N3.frac (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat)) = N3.frac (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21444291595371771483130450894290377005528900643867155610581302643615035263509963998661891417903745367849899497282091379747168619053891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) - ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat))) = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21444291595371771483130450894290377005528900643867155610581302643615035263509963998661891417903745367849899497282091379747168619053891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (219184364632907973771169602463617954573193927989594170334452665093355544634536022082592081222766773888857570113515195597597719216558943 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (337019251308868995036985807872438504219456224239867860226521176877704819295974233976161292230555133518820005787331060194260736091414027331935505157983824093663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) + ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat))) = N3.frac (337019251308868995036985807872438504219456224239867860226521176877704819295974233976161292230555133518820005787331060194260736091414027331935505157983824093663) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((674152967 : Int) * 1099511627776 - (21572894943 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G018082P04AtanUp - q11EdgeS000G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((337019251308868995036985807872438504219456224239867860226521176877704819295974233976161292230555133518820005787331060194260736091414027331935505157983824093663 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) + ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P04AtanUp - q11EdgeS000G018082P04AtanDown)) = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P04AtanSeries.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723ed841c58371cb
  have hBridge52 : q11EdgeS000G018082P04AtanSeries.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1460d71f46912ca3
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) - ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat))) = q11EdgeS000G018082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanH0) + ((q11EdgeS000G018082P04AtanDown * q11EdgeS000G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P04AtanUp - q11EdgeS000G018082P04AtanDown)) = q11EdgeS000G018082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_455e6fd84b57e4cf : q11EdgeS000G018082P04AtanShifted.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8c7466d331da7b7 : q11EdgeS000G018082P04AtanShifted.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanShifted_exact : atanS q11EdgeS000G018082P04AtanReduced = q11EdgeS000G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P04AtanReduced q11EdgeS000G018082P04AtanRatio q11EdgeS000G018082P04AtanIndex q11EdgeS000G018082P04AtanSeries q11EdgeS000G018082P04AtanShifted
    q11EdgeS000G018082P04AtanIndex_exact q11EdgeS000G018082P04AtanRatio_exact q11EdgeS000G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04AtanSeries.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723ed841c58371cb
  have hBridge5 : q11EdgeS000G018082P04AtanSeries.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1460d71f46912ca3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P04AtanSeries.lo) = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P04AtanSeries.hi) = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P04AtanShifted.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455e6fd84b57e4cf
  have hBridge17 : q11EdgeS000G018082P04AtanShifted.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8c7466d331da7b7
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P04AtanSeries.lo) = q11EdgeS000G018082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P04AtanSeries.hi) = q11EdgeS000G018082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2b6abb9aece42498 : q11EdgeS000G018082P04AtanPositive.lo = N3.frac (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f8fd84d5ba11f5a : q11EdgeS000G018082P04AtanPositive.hi = N3.frac (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P04AtanPositive_exact : atanP q11EdgeS000G018082P04AtanMagnitude = q11EdgeS000G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P04AtanMagnitude q11EdgeS000G018082P04AtanReduced q11EdgeS000G018082P04AtanShifted q11EdgeS000G018082P04AtanPositive
    q11EdgeS000G018082P04AtanReduced_exact q11EdgeS000G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04AtanMagnitude = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (13249749857704808179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12989784019704808178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P04AtanShifted.lo = N3.frac (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455e6fd84b57e4cf
  have hBridge24 : q11EdgeS000G018082P04AtanShifted.hi = N3.frac (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8c7466d331da7b7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (337019251324493346531317348990503398354571021600139593930559357487754899878899219528954219159257265564652783102985993984523376239005744450210343025941806424543 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P04AtanShifted.hi) = N3.frac (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (337019251308868995036817035911671165079652423645970874401499817553152831784816705424039408461186540781816409884789529778366315762426620631325354914187073707553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P04AtanShifted.lo) = N3.frac (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P04AtanPositive.lo = N3.frac (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b6abb9aece42498
  have hBridge46 : q11EdgeS000G018082P04AtanPositive.hi = N3.frac (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8fd84d5ba11f5a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P04AtanShifted.hi) = q11EdgeS000G018082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P04AtanShifted.lo) = q11EdgeS000G018082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P04AtanValue_exact : atanI q11EdgeS000G018082P04AtanArgument = q11EdgeS000G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P04AtanArgument q11EdgeS000G018082P04AtanMagnitude q11EdgeS000G018082P04AtanPositive q11EdgeS000G018082P04AtanValue
    q11EdgeS000G018082P04AtanMagnitude_exact q11EdgeS000G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04AtanArgument = N3.frac (13249749857704808179) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (13249749857704808179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13249749857704808179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P04AtanPositive.lo = N3.frac (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b6abb9aece42498
  have hBridge10 : q11EdgeS000G018082P04AtanPositive.hi = N3.frac (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f8fd84d5ba11f5a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705538698839 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216432765626996470432600199456652493201389252596180302383747805679979005750142986126457717397890743958786233834821851812222363908138749939171372264404187128901416527748661248 rfl
  have hInt13 : (508269045216669506856391693493337313203899023752453235792080260790381681551941096464997668647173257201815841138730312172322368011788238348821214804816786827259278682985406173 : Int) * 1099511627776 < ((1705538698839 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111233634223407330755720089195790181935496616212730483043529660266443987269964936817357618843932262172017523246346911295800283472104377905466813347292350471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P04AtanPositive.lo) = N3.frac (1705538698839) 1099511627776 := root129_rdn_cert (1705538698839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705538698841 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216432767431900958318367499251170311909778905056758966053863722703511870205317881334310290629560286216851888985188338247650109685451117708579716517196783807319828135344603135 rfl
  have hInt17 : (508269045216967517712646196625226970936550345768266579835051744958007970481482316903725503725991271272994656994175657370482739421640552879290622401149359520563242010946232611 : Int) * 1099511627776 ≤ (1705538698841 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111233632418502842869952789401272363227106963752151819373413743242911122814790041609505045612262719913951868095980424860372537694792010136058469094499753792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G018082P04AtanPositive.hi) = N3.frac (1705538698841) 1099511627776 := root129_rup_cert (1705538698841 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P04AtanValue.lo = N3.frac (1705538698839) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082P04AtanValue.hi = N3.frac (1705538698841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705538698839 : Int) * 1099511627776 = (1705538698839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P04AtanPositive.lo) = q11EdgeS000G018082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705538698841 : Int) * 1099511627776 = (1705538698841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P04AtanPositive.hi) = q11EdgeS000G018082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P04 : EV := ⟨⟨((-423338304385 : Rat) / 549755813888), ((-846676607529 : Rat) / 1099511627776)⟩, ⟨((138683664305 : Rat) / 274877906944), ((554734657969 : Rat) / 1099511627776)⟩, ⟨((1705538698839 : Rat) / 1099511627776), ((1705538698841 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082P04AtU_exact : edge q11EdgeS000G018082P04U q11EdgeS000G018082Y = q11EdgeS000G018082P04 := by
  refine q11Edge082_exact q11EdgeS000G018082P04U q11EdgeS000G018082Y q11EdgeS000G018082P04LogArgument q11EdgeS000G018082P04AtanArgument q11EdgeS000G018082P04LogValue q11EdgeS000G018082P04AtanValue q11EdgeS000G018082P04
    q11EdgeS000G018082P04LogArgument_exact q11EdgeS000G018082P04AtanArgument_exact q11EdgeS000G018082P04LogValue_exact q11EdgeS000G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P04U = N3.frac (13249749857704808179) (8001610911236605000) := rfl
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
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (13249749857704808179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13249749857704808179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P04LogValue.lo = N3.frac (138683664305) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G018082P04LogValue.hi = N3.frac (554734657969) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (138683664305 : Int) * (274877906944 : Int) = (138683664305 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) = N3.frac (138683664305) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554734657969 : Int) * (1099511627776 : Int) = (554734657969 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) = N3.frac (554734657969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P04AtanValue.lo = N3.frac (1705538698839) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082P04AtanValue.hi = N3.frac (1705538698841) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((138683664305 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136194242639 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-136194242639) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (169189696881614657935114240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13249749857704808179 : Int) * (-136194242639 : Int) * (169189696881614657935114240000 : Int) = (-138810742078946489905205980337 : Int) * 8001610911236605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (-138810742078946489905205980337) (169189696881614657935114240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1705538698839 : Int) * (13746662871631190957228032 : Int) = (692784057945484784503125 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.lo) = N3.frac (692784057945484784503125) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (169189696881614657935114240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199466059460990553156485120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-138810742078946489905205980337 : Int) * 13746662871631190957228032 + (692784057945484784503125 : Int) * 169189696881614657935114240000) * (2199466059460990553156485120000 : Int) = (-1693694197755026803247177744381 : Int) * 169189696881614657935114240000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.lo)) = N3.frac (-1693694197755026803247177744381) (2199466059460990553156485120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554734657969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544776969807 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544776969807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13249749857704808179 : Int) * (-544776969807 : Int) * (8797864237843962212625940480000 : Int) = (-7218158578181154831649809651453 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (-7218158578181154831649809651453) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1705538698841 : Int) * (13746662871631190957228032 : Int) = (692784057946297177746875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.hi) = N3.frac (692784057946297177746875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (676758787526458631740456960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7218158578181154831649809651453 : Int) * 13746662871631190957228032 + (692784057946297177746875 : Int) * 8797864237843962212625940480000) * (676758787526458631740456960000 : Int) = (-521136675468886510607062280881 : Int) * 8797864237843962212625940480000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.hi)) = N3.frac (-521136675468886510607062280881) (676758787526458631740456960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199466059460990553156485120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-846676608770 : Int) * 2199466059460990553156485120000 ≤ (-1693694197755026803247177744381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750690326725156332213154873344 rfl
  have hInt80 : (-1693694197755026803247177744381 : Int) * 1099511627776 < ((-846676608770 : Int)+1) * 2199466059460990553156485120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1448775732735834220943330246655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.lo))) = N3.frac (-846676608770) 1099511627776 := root129_rdn_cert (-846676608770 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (676758787526458631740456960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-846676607529 : Int)-1) * 676758787526458631740456960000 < (-521136675468886510607062280881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449619117115939971897275449343 rfl
  have hInt84 : (-521136675468886510607062280881 : Int) * 1099511627776 ≤ (-846676607529 : Int) * 676758787526458631740456960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227139670410518659843181510656 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.hi))) = N3.frac (-846676607529) 1099511627776 := root129_rup_cert (-846676607529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P04.g.lo = N3.frac (-423338304385) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-846676608770 : Int) * 549755813888 = (-423338304385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.lo))) = q11EdgeS000G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P04.g.hi = N3.frac (-846676607529) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-846676607529 : Int) * 1099511627776 = (-846676607529 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P04AtanValue.hi))) = q11EdgeS000G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P04.l.lo = N3.frac (138683664305) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (138683664305 : Int) * 274877906944 = (138683664305 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.lo) = q11EdgeS000G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P04.l.hi = N3.frac (554734657969) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554734657969 : Int) * 1099511627776 = (554734657969 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P04LogValue.hi) = q11EdgeS000G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P04.a.lo = N3.frac (1705538698839) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705538698839 : Int) * 1099511627776 = (1705538698839 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082P04AtanValue.lo = q11EdgeS000G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P04.a.hi = N3.frac (1705538698841) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705538698841 : Int) * 1099511627776 = (1705538698841 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082P04AtanValue.hi = q11EdgeS000G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P04_exact : edge (q11EdgeS000G018082X - pinnedEdge 4) q11EdgeS000G018082Y = q11EdgeS000G018082P04 := by
  rw [q11EdgeS000G018082P04U_exact]
  exact q11EdgeS000G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
