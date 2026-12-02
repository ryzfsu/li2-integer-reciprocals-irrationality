/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P04U : Rat := ((8281443249444732706739 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082P04LogArgument : Rat := ((68598518998877472583866663890465397376014121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082P04AtanArgument : Rat := ((8281443249444732706739 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082P04U_exact : q11EdgeS000G014082X - pinnedEdge 4 = q11EdgeS000G014082P04U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (24 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (8281443249444732706739 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 4) = N3.frac (8281443249444732706739) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P04U = N3.frac (8281443249444732706739) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281443249444732706739 : Int) * 5000618474289343805000 = (8281443249444732706739 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 4) = q11EdgeS000G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P04LogArgument_exact : q11EdgeS000G014082P04U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P04LogArgument := by
  have hBridge1 : q11EdgeS000G014082P04U = N3.frac (8281443249444732706739) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281443249444732706739 : Int) * (8281443249444732706739 : Int) * (25006185125403884629324626977491878025000000 : Int) = (68582302293773733344864163890465397376014121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082P04U * q11EdgeS000G014082P04U) = N3.frac (68582302293773733344864163890465397376014121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04U ^ 2) = (q11EdgeS000G014082P04U * q11EdgeS000G014082P04U) := pow_two q11EdgeS000G014082P04U
  have hBridge8 : (q11EdgeS000G014082P04U ^ 2) = N3.frac (68582302293773733344864163890465397376014121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68582302293773733344864163890465397376014121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P04U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P04LogArgument = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 = (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P04U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P04AtanArgument_exact : q11EdgeS000G014082P04U / q11EdgeS000G014082Y = q11EdgeS000G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P04U = N3.frac (8281443249444732706739) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281443249444732706739 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (8281443249444732706739 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P04U / q11EdgeS000G014082Y) = N3.frac (8281443249444732706739) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P04AtanArgument = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281443249444732706739 : Int) * 127344827550000000000 = (8281443249444732706739 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P04U / q11EdgeS000G014082Y) = q11EdgeS000G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P04LogK : Int := 2
def q11EdgeS000G014082P04LogDown : Rat := ((94257766765 : Rat) / 137438953472)
def q11EdgeS000G014082P04LogUp : Rat := ((754062134121 : Rat) / 1099511627776)
def q11EdgeS000G014082P04LogY : Rat := ((-43181186707 : Rat) / 231696720237)
theorem q11EdgeS000G014082P04LogK_exact : logRed q11EdgeS000G014082P04LogArgument = q11EdgeS000G014082P04LogK := by
  have hBridge1 : q11EdgeS000G014082P04LogArgument = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1220818058568308671713498905549228082007719 : Int) * 68598518998877472583866663890465397376014121 + (3349023866091138290363035506875685330192055 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P04LogArgument.num = (68598518998877472583866663890465397376014121 : Int) ∧ q11EdgeS000G014082P04LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-1220818058568308671713498905549228082007719) (3349023866091138290363035506875685330192055) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68598518998877472583866663890465397376014121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68598518998877472583866663890465397376014121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68598518998877472583866663890465397376014121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50012370250807769258649253954983756050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68598518998877472583866663890465397376014121 : Int) * 1 * (50012370250807769258649253954983756050000000 : Int) = (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P04LogArgument / pow2z (1 : Int)) = N3.frac (68598518998877472583866663890465397376014121) (50012370250807769258649253954983756050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (50012370250807769258649253954983756050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50012370250807769258649253954983756049999999 rfl
  have hInt41 : (4 : Int) * 50012370250807769258649253954983756050000000 < (68598518998877472583866663890465397376014121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5746075993401340717002975851461167928042362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68598518998877472583866663890465397376014121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G014082P04LogDown_exact : rdn (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK) = q11EdgeS000G014082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogArgument = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68598518998877472583866663890465397376014121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK) = N3.frac (68598518998877472583866663890465397376014121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754062134120 : Int) * 100024740501615538517298507909967512100000000 ≤ (68598518998877472583866663890465397376014121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31219515356874878666487041111042467471824896 rfl
  have hInt18 : (68598518998877472583866663890465397376014121 : Int) * 1099511627776 < ((754062134120 : Int)+1) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68805225144740659850811466798925044628175103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK)) = N3.frac (754062134120) 1099511627776 := root129_rdn_cert (754062134120 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P04LogDown = N3.frac (94257766765) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754062134120 : Int) * 137438953472 = (94257766765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK)) = q11EdgeS000G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P04LogUp_exact : rup (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK) = q11EdgeS000G014082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogArgument = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68598518998877472583866663890465397376014121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (68598518998877472583866663890465397376014121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK) = N3.frac (68598518998877472583866663890465397376014121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754062134121 : Int)-1) * 100024740501615538517298507909967512100000000 < (68598518998877472583866663890465397376014121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31219515356874878666487041111042467471824895 rfl
  have hInt18 : (68598518998877472583866663890465397376014121 : Int) * 1099511627776 ≤ (754062134121 : Int) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68805225144740659850811466798925044628175104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK)) = N3.frac (754062134121) 1099511627776 := root129_rup_cert (754062134121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P04LogUp = N3.frac (754062134121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754062134121 : Int) * 1099511627776 = (754062134121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P04LogArgument / pow2z q11EdgeS000G014082P04LogK)) = q11EdgeS000G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P04LogY_exact : logCoordinate q11EdgeS000G014082P04LogDown = q11EdgeS000G014082P04LogY := by
  have hBridge1 : q11EdgeS000G014082P04LogDown = N3.frac (94257766765) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((94257766765 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-43181186707 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P04LogDown - (1 : Rat)) = N3.frac (-43181186707) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((94257766765 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231696720237 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P04LogDown + (1 : Rat)) = N3.frac (231696720237) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-43181186707 : Int) * 137438953472 * (231696720237 : Int) = (-43181186707 : Int) * 137438953472 * (231696720237 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P04LogDown - (1 : Rat)) / (q11EdgeS000G014082P04LogDown + (1 : Rat))) = N3.frac (-43181186707) (231696720237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P04LogDown = ((q11EdgeS000G014082P04LogDown - (1 : Rat)) / (q11EdgeS000G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P04LogDown = N3.frac (-43181186707) (231696720237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt23 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-43181186707 : Int) * 231696720237 = (-43181186707 : Int) * 231696720237 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P04LogDown = q11EdgeS000G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P04LogH0 : Rat := ((19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612 : Rat) / 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985)
def q11EdgeS000G014082P04LogH1 : Rat := ((120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923 : Rat) / 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065)
def q11EdgeS000G014082P04LogH2 : Rat := ((1357384112914669004717442583445997694369432650044088021266436265217632 : Rat) / 6618164189907978469147337353331034051035401237469322777895246834022385)
def q11EdgeS000G014082P04LogH3 : Rat := ((3620187224385924690265861322555247936849065519 : Rat) / 24656291768288257673671100047249094277834326133)
def q11EdgeS000G014082P04LogH4 : Rat := ((7497513652138669632500 : Rat) / 65613007983823233188651)
def q11EdgeS000G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P04LogP1 : Rat := ((1864614885424793503849 : Rat) / 53683370168582645336169)
def q11EdgeS000G014082P04LogP2 : Rat := ((3476788670947715805836749905642310377814801 : Rat) / 2881904232657069078740777927600543487019596561)
def q11EdgeS000G014082P04LogP3 : Rat := ((6482871909325395189987361862727468973971568878208409312802669049 : Rat) / 154710331712134561616431262805141055738489899057724428574174601314809)
def q11EdgeS000G014082P04LogP4 : Rat := ((12088059462430384053124429131754307834938941798342971861906270310136402404643854669601 : Rat) / 8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721)
def q11EdgeS000G014082P04LogP5 : Rat := ((22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249 : Rat) / 445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849)
def q11EdgeS000G014082P04LogP6 : Rat := ((42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401 : Rat) / 23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481)
theorem q11EdgeS000G014082P04LogH6_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 6 0 = q11EdgeS000G014082P04LogH6 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P04LogH5_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 5 1 = q11EdgeS000G014082P04LogH5 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53683370168582645336169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH6)) = q11EdgeS000G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 5 0 q11EdgeS000G014082P04LogH6 q11EdgeS000G014082P04LogH5 q11EdgeS000G014082P04LogH6_exact hBridge32
theorem q11EdgeS000G014082P04LogH4_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 4 2 = q11EdgeS000G014082P04LogH4 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH4 = N3.frac (7497513652138669632500) (65613007983823233188651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (590517071854409098697859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (1 : Int) * (590517071854409098697859 : Int) = (1864614885424793503849 : Int) * 53683370168582645336169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH5) = N3.frac (1864614885424793503849) (590517071854409098697859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (590517071854409098697859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65613007983823233188651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 590517071854409098697859 + (1864614885424793503849 : Int) * 9) * (65613007983823233188651 : Int) = (7497513652138669632500 : Int) * 9 * 590517071854409098697859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH5)) = N3.frac (7497513652138669632500) (65613007983823233188651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65613007983823233188651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65613007983823233188651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7497513652138669632500 : Int) * 65613007983823233188651 = (7497513652138669632500 : Int) * 65613007983823233188651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH5)) = q11EdgeS000G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 4 1 q11EdgeS000G014082P04LogH5 q11EdgeS000G014082P04LogH4 q11EdgeS000G014082P04LogH5_exact hBridge32
theorem q11EdgeS000G014082P04LogH3_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 3 3 = q11EdgeS000G014082P04LogH3 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH3 = N3.frac (3620187224385924690265861322555247936849065519) (24656291768288257673671100047249094277834326133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH4 = N3.frac (7497513652138669632500) (65613007983823233188651) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65613007983823233188651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3522327395469751096238728578178442039690618019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (7497513652138669632500 : Int) * (3522327395469751096238728578178442039690618019 : Int) = (13979975559453370575304677768115128165492500 : Int) * 53683370168582645336169 * 65613007983823233188651 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH4) = N3.frac (13979975559453370575304677768115128165492500) (3522327395469751096238728578178442039690618019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3522327395469751096238728578178442039690618019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24656291768288257673671100047249094277834326133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3522327395469751096238728578178442039690618019 + (13979975559453370575304677768115128165492500 : Int) * 7) * (24656291768288257673671100047249094277834326133 : Int) = (3620187224385924690265861322555247936849065519 : Int) * 7 * 3522327395469751096238728578178442039690618019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH4)) = N3.frac (3620187224385924690265861322555247936849065519) (24656291768288257673671100047249094277834326133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24656291768288257673671100047249094277834326133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24656291768288257673671100047249094277834326133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3620187224385924690265861322555247936849065519 : Int) * 24656291768288257673671100047249094277834326133 = (3620187224385924690265861322555247936849065519 : Int) * 24656291768288257673671100047249094277834326133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH4)) = q11EdgeS000G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 3 2 q11EdgeS000G014082P04LogH4 q11EdgeS000G014082P04LogH3 q11EdgeS000G014082P04LogH4_exact hBridge32
theorem q11EdgeS000G014082P04LogH2_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 2 4 = q11EdgeS000G014082P04LogH2 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH2 = N3.frac (1357384112914669004717442583445997694369432650044088021266436265217632) (6618164189907978469147337353331034051035401237469322777895246834022385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH3 = N3.frac (3620187224385924690265861322555247936849065519) (24656291768288257673671100047249094277834326133) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24656291768288257673671100047249094277834326133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1323632837981595693829467470666206810207080247493864555579049366804477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (3620187224385924690265861322555247936849065519 : Int) * (1323632837981595693829467470666206810207080247493864555579049366804477 : Int) = (6750254986614662177595022555958176832470480510044693137477379682631 : Int) * 53683370168582645336169 * 24656291768288257673671100047249094277834326133 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH3) = N3.frac (6750254986614662177595022555958176832470480510044693137477379682631) (1323632837981595693829467470666206810207080247493864555579049366804477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1323632837981595693829467470666206810207080247493864555579049366804477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6618164189907978469147337353331034051035401237469322777895246834022385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1323632837981595693829467470666206810207080247493864555579049366804477 + (6750254986614662177595022555958176832470480510044693137477379682631 : Int) * 5) * (6618164189907978469147337353331034051035401237469322777895246834022385 : Int) = (1357384112914669004717442583445997694369432650044088021266436265217632 : Int) * 5 * 1323632837981595693829467470666206810207080247493864555579049366804477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH3)) = N3.frac (1357384112914669004717442583445997694369432650044088021266436265217632) (6618164189907978469147337353331034051035401237469322777895246834022385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6618164189907978469147337353331034051035401237469322777895246834022385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6618164189907978469147337353331034051035401237469322777895246834022385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1357384112914669004717442583445997694369432650044088021266436265217632 : Int) * 6618164189907978469147337353331034051035401237469322777895246834022385 = (1357384112914669004717442583445997694369432650044088021266436265217632 : Int) * 6618164189907978469147337353331034051035401237469322777895246834022385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH3)) = q11EdgeS000G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 2 3 q11EdgeS000G014082P04LogH3 q11EdgeS000G014082P04LogH2 q11EdgeS000G014082P04LogH3_exact hBridge32
theorem q11EdgeS000G014082P04LogH1_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 1 5 = q11EdgeS000G014082P04LogH1 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH1 = N3.frac (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923) (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH2 = N3.frac (1357384112914669004717442583445997694369432650044088021266436265217632) (6618164189907978469147337353331034051035401237469322777895246834022385) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6618164189907978469147337353331034051035401237469322777895246834022385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (1357384112914669004717442583445997694369432650044088021266436265217632 : Int) * (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) = (2530998622179820514438267558690261839825428733543969144758043185910143079135559343814665568 : Int) * 53683370168582645336169 * 6618164189907978469147337353331034051035401237469322777895246834022385 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH2) = N3.frac (2530998622179820514438267558690261839825428733543969144758043185910143079135559343814665568) (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 + (2530998622179820514438267558690261839825428733543969144758043185910143079135559343814665568 : Int) * 3) * (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) = (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923 : Int) * 3 * 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH2)) = N3.frac (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923) (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923 : Int) * 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 = (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923 : Int) * 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH2)) = q11EdgeS000G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 1 4 q11EdgeS000G014082P04LogH2 q11EdgeS000G014082P04LogH1 q11EdgeS000G014082P04LogH2_exact hBridge32
theorem q11EdgeS000G014082P04LogH0_exact : hsum (q11EdgeS000G014082P04LogY ^ 2) 0 6 = q11EdgeS000G014082P04LogH0 := by
  have hBridge1 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt2 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge6 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge8 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P04LogH0 = N3.frac (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612) (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P04LogH1 = N3.frac (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923) (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065) := rfl
  have hInt19 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1864614885424793503849 : Int) * (120959451303275787352791950939615219563481715190236246973607941815011908201497854495413379923 : Int) * (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) = (225542793432903471500881629271353007702974865507263962855030313408487760317578707860285765953748579412166999823627 : Int) * 53683370168582645336169 * 355285358043287900515061050142774873170968859370076833486549695887305295367086885454796143065 := rfl
  have hBridge23 : ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH1) = N3.frac (225542793432903471500881629271353007702974865507263962855030313408487760317578707860285765953748579412166999823627) (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 + (225542793432903471500881629271353007702974865507263962855030313408487760317578707860285765953748579412166999823627 : Int) * 1) * (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) = (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612 : Int) * 1 * 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH1)) = N3.frac (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612) (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612 : Int) * 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 = (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612 : Int) * 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P04LogY ^ 2) * q11EdgeS000G014082P04LogH1)) = q11EdgeS000G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 0 5 q11EdgeS000G014082P04LogH1 q11EdgeS000G014082P04LogH0 q11EdgeS000G014082P04LogH1_exact hBridge32
theorem q11EdgeS000G014082P04LogP0_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P04LogP0 := by
  have hBridge1 : q11EdgeS000G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P04LogP1_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P04LogP1 := by
  have hBridge1 : q11EdgeS000G014082P04LogP1 = N3.frac (1864614885424793503849) (53683370168582645336169) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1864614885424793503849 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 1 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP0 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1864614885424793503849 : Int) * 53683370168582645336169 = (1864614885424793503849 : Int) * 53683370168582645336169 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP0 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 0 q11EdgeS000G014082P04LogP0 q11EdgeS000G014082P04LogP1 q11EdgeS000G014082P04LogP0_exact hBridge19
theorem q11EdgeS000G014082P04LogP2_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P04LogP2 := by
  have hBridge1 : q11EdgeS000G014082P04LogP2 = N3.frac (3476788670947715805836749905642310377814801) (2881904232657069078740777927600543487019596561) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP1 = N3.frac (1864614885424793503849) (53683370168582645336169) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2881904232657069078740777927600543487019596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1864614885424793503849 : Int) * (1864614885424793503849 : Int) * (2881904232657069078740777927600543487019596561 : Int) = (3476788670947715805836749905642310377814801 : Int) * 53683370168582645336169 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP1 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (3476788670947715805836749905642310377814801) (2881904232657069078740777927600543487019596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2881904232657069078740777927600543487019596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2881904232657069078740777927600543487019596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3476788670947715805836749905642310377814801 : Int) * 2881904232657069078740777927600543487019596561 = (3476788670947715805836749905642310377814801 : Int) * 2881904232657069078740777927600543487019596561 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP1 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 1 q11EdgeS000G014082P04LogP1 q11EdgeS000G014082P04LogP2 q11EdgeS000G014082P04LogP1_exact hBridge19
theorem q11EdgeS000G014082P04LogP3_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P04LogP3 := by
  have hBridge1 : q11EdgeS000G014082P04LogP3 = N3.frac (6482871909325395189987361862727468973971568878208409312802669049) (154710331712134561616431262805141055738489899057724428574174601314809) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP2 = N3.frac (3476788670947715805836749905642310377814801) (2881904232657069078740777927600543487019596561) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (2881904232657069078740777927600543487019596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154710331712134561616431262805141055738489899057724428574174601314809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3476788670947715805836749905642310377814801 : Int) * (1864614885424793503849 : Int) * (154710331712134561616431262805141055738489899057724428574174601314809 : Int) = (6482871909325395189987361862727468973971568878208409312802669049 : Int) * 2881904232657069078740777927600543487019596561 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP2 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (6482871909325395189987361862727468973971568878208409312802669049) (154710331712134561616431262805141055738489899057724428574174601314809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154710331712134561616431262805141055738489899057724428574174601314809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154710331712134561616431262805141055738489899057724428574174601314809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6482871909325395189987361862727468973971568878208409312802669049 : Int) * 154710331712134561616431262805141055738489899057724428574174601314809 = (6482871909325395189987361862727468973971568878208409312802669049 : Int) * 154710331712134561616431262805141055738489899057724428574174601314809 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP2 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 2 q11EdgeS000G014082P04LogP2 q11EdgeS000G014082P04LogP3 q11EdgeS000G014082P04LogP2_exact hBridge19
theorem q11EdgeS000G014082P04LogP4_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P04LogP4 := by
  have hBridge1 : q11EdgeS000G014082P04LogP4 = N3.frac (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601) (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP3 = N3.frac (6482871909325395189987361862727468973971568878208409312802669049) (154710331712134561616431262805141055738489899057724428574174601314809) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (154710331712134561616431262805141055738489899057724428574174601314809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6482871909325395189987361862727468973971568878208409312802669049 : Int) * (1864614885424793503849 : Int) * (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 : Int) = (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601 : Int) * 154710331712134561616431262805141055738489899057724428574174601314809 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP3 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601) (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601 : Int) * 8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 = (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601 : Int) * 8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP3 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 3 q11EdgeS000G014082P04LogP3 q11EdgeS000G014082P04LogP4 q11EdgeS000G014082P04LogP3_exact hBridge19
theorem q11EdgeS000G014082P04LogP5_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P04LogP5 := by
  have hBridge1 : q11EdgeS000G014082P04LogP5 = N3.frac (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249) (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP4 = N3.frac (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601) (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12088059462430384053124429131754307834938941798342971861906270310136402404643854669601 : Int) * (1864614885424793503849 : Int) * (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 : Int) = (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249 : Int) * 8305372006206730141910518055285646385814856452806990912672590293469474437152680439203026721 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP4 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249) (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249 : Int) * 445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 = (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249 : Int) * 445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP4 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 4 q11EdgeS000G014082P04LogP4 q11EdgeS000G014082P04LogP5 q11EdgeS000G014082P04LogP4_exact hBridge19
theorem q11EdgeS000G014082P04LogP6_exact : (q11EdgeS000G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P04LogP6 := by
  have hBridge1 : q11EdgeS000G014082P04LogP6 = N3.frac (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401) (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481) := rfl
  have hBridge2 : q11EdgeS000G014082P04LogP5 = N3.frac (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249) (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849) := rfl
  have hBridge3 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hInt4 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge8 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge10 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge9.trans hBridge8
  have hInt11 : (445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22539575609547721515503303535362168958755075236742439898340988294556682237514886819306873744950349016794249 : Int) * (1864614885424793503849 : Int) * (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 : Int) = (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401 : Int) * 445860359796979774005630433732590562775089132835604672734155035015712998711851324249923477927117137198299334771849 * 53683370168582645336169 := rfl
  have hBridge15 : (q11EdgeS000G014082P04LogP5 * (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401) (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401 : Int) * 23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 = (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401 : Int) * 23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 := rfl
  have hBridge19 : (q11EdgeS000G014082P04LogP5 * (q11EdgeS000G014082P04LogY ^ 2)) = q11EdgeS000G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04LogY ^ 2) 5 q11EdgeS000G014082P04LogP5 q11EdgeS000G014082P04LogP6 q11EdgeS000G014082P04LogP5_exact hBridge19
def q11EdgeS000G014082P04LogPositive : QI := ⟨((1109569680485 : Rat) / 1099511627776), ((1109569681979 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P04LogPositive_exact : logPos q11EdgeS000G014082P04LogArgument q11EdgeS000G014082P04LogK = q11EdgeS000G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P04LogArgument q11EdgeS000G014082P04LogK q11EdgeS000G014082P04LogDown q11EdgeS000G014082P04LogUp q11EdgeS000G014082P04LogY q11EdgeS000G014082P04LogH0 q11EdgeS000G014082P04LogP6 q11EdgeS000G014082P04LogPositive
    q11EdgeS000G014082P04LogDown_exact q11EdgeS000G014082P04LogUp_exact q11EdgeS000G014082P04LogY_exact q11EdgeS000G014082P04LogH0_exact q11EdgeS000G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04LogDown = N3.frac (94257766765) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G014082P04LogUp = N3.frac (754062134121) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P04LogY = N3.frac (-43181186707) (231696720237) := rfl
  have hBridge7 : q11EdgeS000G014082P04LogH0 = N3.frac (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612) (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985) := rfl
  have hBridge8 : q11EdgeS000G014082P04LogP6 = N3.frac (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401) (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (94257766765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94257766764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231696720237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231696720236 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-43181186707 : Int) * 1 < (0 : Int) * 231696720237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43181186706 rfl
  have hBridge16 : q11EdgeS000G014082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P04LogY) = N3.frac (43181186707) (231696720237) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-43181186707) (231696720237))
  have hInt18 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-43181186707 : Int) * (19298458184748149359519516850054393748637343325697019407593884589080654927435663134107012321724870559561638542841612 : Int) * (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) = (-833330326032842137266134724912631299565602748979383305952714064072501733903438906524231678782351187917838677993291066100851684 : Int) * 231696720237 * 19072915391315245888018635220783040740934368460189755444738854275672167167118084426246726555771121980149471543017985 := rfl
  have hBridge22 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0) = N3.frac (-833330326032842137266134724912631299565602748979383305952714064072501733903438906524231678782351187917838677993291066100851684) (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-833330326032842137266134724912631299565602748979383305952714064072501733903438906524231678782351187917838677993291066100851684 : Int) * (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) = (-1666660652065684274532269449825262599131205497958766611905428128145003467806877813048463357564702375835677355986582132201703368 : Int) * 1 * 4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) = N3.frac (-1666660652065684274532269449825262599131205497958766611905428128145003467806877813048463357564702375835677355986582132201703368) (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5545727435237677621127884862654969374111494752202102721765772763187388993061202266722768898410731415684830329998647185069708415261663709641323755997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43181186707 : Int) * (42027628192720294954091454599454556789900749182914764720491927808818717956103591314180352173922148202347394797175846178222564401 : Int) * (5545727435237677621127884862654969374111494752202102721765772763187388993061202266722768898410731415684830329998647185069708415261663709641323755997 : Int) = (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 231696720237 * 23935286738478708995571585263289457298799453753107217841838080982207101595042515874621326690017351087882116424309267703523865031522706481 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) = N3.frac (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507) (5545727435237677621127884862654969374111494752202102721765772763187388993061202266722768898410731415684830329998647185069708415261663709641323755997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231696720237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-43181186707 : Int) * (-43181186707 : Int) * (53683370168582645336169 : Int) = (1864614885424793503849 : Int) * 231696720237 * 231696720237 := rfl
  have hBridge37 : (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) = N3.frac (1864614885424793503849) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P04LogY ^ 2) = (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogY) := pow_two q11EdgeS000G014082P04LogY
  have hBridge39 : (q11EdgeS000G014082P04LogY ^ 2) = N3.frac (1864614885424793503849) (53683370168582645336169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53683370168582645336169 - (1864614885424793503849 : Int) * 1) * (53683370168582645336169 : Int) = (51818755283157851832320 : Int) * 1 * 53683370168582645336169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2)) = N3.frac (51818755283157851832320) (53683370168582645336169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5545727435237677621127884862654969374111494752202102721765772763187388993061202266722768898410731415684830329998647185069708415261663709641323755997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53683370168582645336169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5353104544875542014062886651991104648948041441375634890784368995129418146153941807003806033775597465713839962391490918718193315727313847107882844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51818755283157851832320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 53683370168582645336169 * (5353104544875542014062886651991104648948041441375634890784368995129418146153941807003806033775597465713839962391490918718193315727313847107882844160 : Int) = (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 5545727435237677621127884862654969374111494752202102721765772763187388993061202266722768898410731415684830329998647185069708415261663709641323755997 * (51818755283157851832320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))) = N3.frac (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507) (5353104544875542014062886651991104648948041441375634890784368995129418146153941807003806033775597465713839962391490918718193315727313847107882844160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5353104544875542014062886651991104648948041441375634890784368995129418146153941807003806033775597465713839962391490918718193315727313847107882844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * (2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 : Int) = (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 1 * 5353104544875542014062886651991104648948041441375634890784368995129418146153941807003806033775597465713839962391490918718193315727313847107882844160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2)))) = N3.frac (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507) (2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G014082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G014082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754062134121 : Int) * 137438953472 - (94257766765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754062134120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94257766765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (754062134120 : Int) = (1 : Int) * 1099511627776 * (94257766765 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) / q11EdgeS000G014082P04LogDown) = N3.frac (1) (754062134120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1666660652065684274532269449825262599131205497958766611905428128145003467806877813048463357564702375835677355986582132201703368 : Int) * 2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 - (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445) * (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) = (-77727852562253808779393813413894120826437913918557947893233248996483961111767871503591915786928391098070875206677583973525689139951647258410795276423 : Int) * 4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 * 2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) = N3.frac (-77727852562253808779393813413894120826437913918557947893233248996483961111767871503591915786928391098070875206677583973525689139951647258410795276423) (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77727852562253808779393813413894120826437913918557947893233248996483961111767871503591915786928391098070875206677583973525689139951647258410795276423 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160) * (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Int) = (19834501769259047697417303822495282506275462265320125330159727808484821259580362508397154484240053746020652904744681624798698618806186254471204223612224388940592169 : Int) * 206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogK : Rat) * L2.lo)) = N3.frac (19834501769259047697417303822495282506275462265320125330159727808484821259580362508397154484240053746020652904744681624798698618806186254471204223612224388940592169) (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1666660652065684274532269449825262599131205497958766611905428128145003467806877813048463357564702375835677355986582132201703368 : Int) * 2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 + (1814802859842232034640733094612261117106638822466620149862538603598966461178882606770845283893145618008087270411890610132540950799912617507 : Int) * 4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445) * (41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032 : Int) = (-15545570456554833672738016015844244851229940376827113846674749183530603231505407296408798868843643475705290006686428866018907035908068167044850436069 : Int) * 4419131941525539905989118354992322918626443563098862239213105832634325391247255632851434462729540227238293575546030781204462445 * 2676552272437771007031443325995552324474020720687817445392184497564709073076970903501903016887798732856919981195745459359096657863656923553941422080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) = N3.frac (-15545570456554833672738016015844244851229940376827113846674749183530603231505407296408798868843643475705290006686428866018907035908068167044850436069) (41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754062134120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15545570456554833672738016015844244851229940376827113846674749183530603231505407296408798868843643475705290006686428866018907035908068167044850436069 : Int) * 754062134120 + (1 : Int) * 41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032) * (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) = (-77727852282500855972505999112493711294871160912296934674815835627108909653636218092057011450881196181411255864597034068090768830850832868480545318777 : Int) * 41218904995541673508284227220331505796899919098592388659039641262496519725385351913929306460072100485996567710414480074130088531100316622730697900032 * 754062134120 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) / q11EdgeS000G014082P04LogDown)) = N3.frac (-77727852282500855972505999112493711294871160912296934674815835627108909653636218092057011450881196181411255864597034068090768830850832868480545318777) (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-77727852282500855972505999112493711294871160912296934674815835627108909653636218092057011450881196181411255864597034068090768830850832868480545318777 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160) * (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Int) = (19834501795938368300530478580582042671170481346289394918285568239732625457342093639393846143528560104720347767747579927858742524656115986857941173814880483131886551 : Int) * 206094524977708367541421136101657528984499595492961943295198206312482598626926759569646532300360502429982838552072400370650442655501583113653489500160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) / q11EdgeS000G014082P04LogDown)) + ((q11EdgeS000G014082P04LogK : Rat) * L2.hi)) = N3.frac (19834501795938368300530478580582042671170481346289394918285568239732625457342093639393846143528560104720347767747579927858742524656115986857941173814880483131886551) (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109569680485 : Int) * 19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 ≤ (19834501769259047697417303822495282506275462265320125330159727808484821259580362508397154484240053746020652904744681624798698618806186254471204223612224388940592169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18059867869413562545280154582895362428034102436162464569791605728649560932542895894099611772412309860878937024159128226983219417725542284957372496237427898548486144 rfl
  have hInt115 : (19834501769259047697417303822495282506275462265320125330159727808484821259580362508397154484240053746020652904744681624798698618806186254471204223612224388940592169 : Int) * 1099511627776 < ((1109569680485 : Int)+1) * 19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1594837652905121798193388212443986268150017312235547905717866766666238649645401336587198940436401384656230531847532269790542584790401539205443503762572101451513855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogK : Rat) * L2.lo))) = N3.frac (1109569680485) 1099511627776 := root129_rdn_cert (1109569680485 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109569681979 : Int)-1) * 19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 < (19834501795938368300530478580582042671170481346289394918285568239732625457342093639393846143528560104720347767747579927858742524656115986857941173814880483131886551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7807747334358669154409449479084360896244466751945732323456178528887596367241066053759233950914457851695808509552043330841678493182622480321339699233892179772440575 rfl
  have hInt119 : (19834501795938368300530478580582042671170481346289394918285568239732625457342093639393846143528560104720347767747579927858742524656115986857941173814880483131886551 : Int) * 1099511627776 ≤ (1109569681979 : Int) * 19654705522318684343473542795339348696184119748398012475509472495315799582188297230686810712848711245535167556006660496773762002515943824162816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11846958187960015189064093316254987799939652996452280152053293966428203214947231176927576761934253393839359046454617165932083509333321343841476300766107820227559424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) / q11EdgeS000G014082P04LogDown)) + ((q11EdgeS000G014082P04LogK : Rat) * L2.hi))) = N3.frac (1109569681979) 1099511627776 := root129_rup_cert (1109569681979 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P04LogPositive.lo = N3.frac (1109569680485) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G014082P04LogPositive.hi = N3.frac (1109569681979) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109569680485 : Int) * 1099511627776 = (1109569680485 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogK : Rat) * L2.lo))) = q11EdgeS000G014082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109569681979 : Int) * 1099511627776 = (1109569681979 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P04LogY * q11EdgeS000G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P04LogY) * q11EdgeS000G014082P04LogP6) / ((1 : Rat) - (q11EdgeS000G014082P04LogY ^ 2))))) + ((q11EdgeS000G014082P04LogUp - q11EdgeS000G014082P04LogDown) / q11EdgeS000G014082P04LogDown)) + ((q11EdgeS000G014082P04LogK : Rat) * L2.hi))) = q11EdgeS000G014082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P04LogValue : QI := ⟨((1109569680485 : Rat) / 1099511627776), ((1109569681979 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P04LogValue_exact : logI q11EdgeS000G014082P04LogArgument = q11EdgeS000G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P04LogArgument q11EdgeS000G014082P04LogK q11EdgeS000G014082P04LogPositive q11EdgeS000G014082P04LogValue q11EdgeS000G014082P04LogK_exact q11EdgeS000G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04LogArgument = N3.frac (68598518998877472583866663890465397376014121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (68598518998877472583866663890465397376014121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68598518998877472583866663890465397376014120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P04LogPositive.lo = N3.frac (1109569680485) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082P04LogPositive.hi = N3.frac (1109569681979) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P04LogValue.lo = N3.frac (1109569680485) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082P04LogValue.hi = N3.frac (1109569681979) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109569680485 : Int) * 1099511627776 = (1109569680485 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082P04LogPositive.lo = q11EdgeS000G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109569681979 : Int) * 1099511627776 = (1109569681979 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P04LogPositive.hi = q11EdgeS000G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P04AtanMagnitude : Rat := ((8281443249444732706739 : Rat) / 127344827550000000000)
def q11EdgeS000G014082P04AtanReduced : Rat := ((127344827550000000000 : Rat) / 8281443249444732706739)
def q11EdgeS000G014082P04AtanRatio : Rat := ((127344827550000000000 : Rat) / 8281443249444732706739)
def q11EdgeS000G014082P04AtanDown : Rat := ((8453666493 : Rat) / 549755813888)
def q11EdgeS000G014082P04AtanUp : Rat := ((16907332987 : Rat) / 1099511627776)
def q11EdgeS000G014082P04AtanIndex : Nat := 0
theorem q11EdgeS000G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P04AtanArgument = q11EdgeS000G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P04AtanArgument = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (8281443249444732706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281443249444732706739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P04AtanMagnitude = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281443249444732706739 : Int) * 127344827550000000000 = (8281443249444732706739 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P04AtanArgument = q11EdgeS000G014082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P04AtanMagnitude = q11EdgeS000G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P04AtanMagnitude = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (8281443249444732706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8154098421894732706738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (8281443249444732706739 : Int) = (127344827550000000000 : Int) * 1 * (8281443249444732706739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P04AtanMagnitude) = N3.frac (127344827550000000000) (8281443249444732706739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P04AtanReduced = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hInt14 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 8281443249444732706739 = (127344827550000000000 : Int) * 8281443249444732706739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P04AtanMagnitude) = q11EdgeS000G014082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P04AtanIndex_exact : atIdx q11EdgeS000G014082P04AtanReduced = q11EdgeS000G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P04AtanReduced = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281443249444732706739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281443249444732706738 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 8281443249444732706739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7262684629044732706738 rfl
  have hBridge13 : q11EdgeS000G014082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P04AtanIndex]
theorem q11EdgeS000G014082P04AtanRatio_exact : (q11EdgeS000G014082P04AtanReduced - (q11EdgeS000G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P04AtanReduced * ((q11EdgeS000G014082P04AtanIndex : Rat) / 4)) = q11EdgeS000G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P04AtanReduced = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 8281443249444732706739) * (8281443249444732706739 : Int) = (127344827550000000000 : Int) * 8281443249444732706739 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P04AtanReduced - ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (8281443249444732706739) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281443249444732706739 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P04AtanReduced * ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P04AtanReduced * ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (8281443249444732706739 : Int) = (127344827550000000000 : Int) * 8281443249444732706739 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P04AtanReduced - ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P04AtanReduced * ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (8281443249444732706739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P04AtanRatio = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hInt35 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281443249444732706739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 8281443249444732706739 = (127344827550000000000 : Int) * 8281443249444732706739 := rfl
  have hBridge38 : ((q11EdgeS000G014082P04AtanReduced - ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P04AtanReduced * ((q11EdgeS000G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P04AtanDown_exact : rdn q11EdgeS000G014082P04AtanRatio = q11EdgeS000G014082P04AtanDown := by
  have hBridge1 : q11EdgeS000G014082P04AtanRatio = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hInt2 : 0 < (8281443249444732706739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16907332986 : Int) * 8281443249444732706739 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5330554552198640807346 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((16907332986 : Int)+1) * 8281443249444732706739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950888697246091899392 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P04AtanRatio) = N3.frac (16907332986) 1099511627776 := root129_rdn_cert (16907332986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16907332986 : Int) * 549755813888 = (8453666493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P04AtanRatio) = q11EdgeS000G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P04AtanUp_exact : rup q11EdgeS000G014082P04AtanRatio = q11EdgeS000G014082P04AtanUp := by
  have hBridge1 : q11EdgeS000G014082P04AtanRatio = N3.frac (127344827550000000000) (8281443249444732706739) := rfl
  have hInt2 : 0 < (8281443249444732706739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16907332987 : Int)-1) * 8281443249444732706739 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5330554552198640807345 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (16907332987 : Int) * 8281443249444732706739 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2950888697246091899393 rfl
  have hBridge5 : (rup q11EdgeS000G014082P04AtanRatio) = N3.frac (16907332987) 1099511627776 := root129_rup_cert (16907332987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P04AtanUp = N3.frac (16907332987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16907332987 : Int) * 1099511627776 = (16907332987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P04AtanRatio) = q11EdgeS000G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P04AtanH0 : Rat := ((970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G014082P04AtanH1 : Rat := ((3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G014082P04AtanH2 : Rat := ((2125378909592510049568366975843285687688393918477606202725800118667899093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G014082P04AtanH3 : Rat := ((1004597621571406489813597700496198226240510554935 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G014082P04AtanH4 : Rat := ((3323902823645656392170543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P04AtanP1 : Rat := ((71464477174870919049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G014082P04AtanP2 : Rat := ((5107171497877646575272083075041911064401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G014082P04AtanP3 : Rat := ((364981340938228396067382559229458451863187805302124696674649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G014082P04AtanP4 : Rat := ((26083200708733804157108758912427136719961468810570546360709250763469224769488801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G014082P04AtanP5 : Rat := ((1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G014082P04AtanP6 : Rat := ((133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G014082P04AtanH6_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 6 0 = q11EdgeS000G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P04AtanH5_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 5 1 = q11EdgeS000G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-71464477174870919049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH6)) = q11EdgeS000G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 5 0 q11EdgeS000G014082P04AtanH6 q11EdgeS000G014082P04AtanH5 q11EdgeS000G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ada7ac1f6bad38e : q11EdgeS000G014082P04AtanH4 = N3.frac (3323902823645656392170543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanH4_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 4 2 = q11EdgeS000G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH4 = N3.frac (3323902823645656392170543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ada7ac1f6bad38e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-71464477174870919049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-71464477174870919049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH5) = N3.frac (-71464477174870919049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-71464477174870919049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323902823645656392170543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH5)) = N3.frac (3323902823645656392170543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323902823645656392170543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323902823645656392170543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH5)) = q11EdgeS000G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 4 1 q11EdgeS000G014082P04AtanH5 q11EdgeS000G014082P04AtanH4 q11EdgeS000G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_665bf5c80c12aef5 : q11EdgeS000G014082P04AtanH3 = N3.frac (1004597621571406489813597700496198226240510554935) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanH3_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 3 3 = q11EdgeS000G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH3 = N3.frac (1004597621571406489813597700496198226240510554935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_665bf5c80c12aef5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH4 = N3.frac (3323902823645656392170543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ada7ac1f6bad38e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-71464477174870919049 : Int) * (3323902823645656392170543 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-26393441941323778776517428035192824706152623 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH4) = N3.frac (-26393441941323778776517428035192824706152623) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-26393441941323778776517428035192824706152623 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004597621571406489813597700496198226240510554935 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH4)) = N3.frac (1004597621571406489813597700496198226240510554935) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004597621571406489813597700496198226240510554935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004597621571406489813597700496198226240510554935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH4)) = q11EdgeS000G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 3 2 q11EdgeS000G014082P04AtanH4 q11EdgeS000G014082P04AtanH3 q11EdgeS000G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e51a1b1fa9a68cd2 : q11EdgeS000G014082P04AtanH2 = N3.frac (2125378909592510049568366975843285687688393918477606202725800118667899093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanH2_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 2 4 = q11EdgeS000G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH2 = N3.frac (2125378909592510049568366975843285687688393918477606202725800118667899093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e51a1b1fa9a68cd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH3 = N3.frac (1004597621571406489813597700496198226240510554935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_665bf5c80c12aef5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-71464477174870919049 : Int) * (1004597621571406489813597700496198226240510554935 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-71793043796719392307565947607630333309528990174571252851468452456815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH3) = N3.frac (-71793043796719392307565947607630333309528990174571252851468452456815) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-71793043796719392307565947607630333309528990174571252851468452456815 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125378909592510049568366975843285687688393918477606202725800118667899093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH3)) = N3.frac (2125378909592510049568366975843285687688393918477606202725800118667899093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125378909592510049568366975843285687688393918477606202725800118667899093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125378909592510049568366975843285687688393918477606202725800118667899093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH3)) = q11EdgeS000G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 2 3 q11EdgeS000G014082P04AtanH3 q11EdgeS000G014082P04AtanH2 q11EdgeS000G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b337b8f4fc0a7490 : q11EdgeS000G014082P04AtanH1 = N3.frac (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanH1_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 1 5 = q11EdgeS000G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH1 = N3.frac (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b337b8f4fc0a7490
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH2 = N3.frac (2125378909592510049568366975843285687688393918477606202725800118667899093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e51a1b1fa9a68cd2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-71464477174870919049 : Int) * (2125378909592510049568366975843285687688393918477606202725800118667899093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-151889092572525977057451136127500924456052560355920192344676659483303021065348137006903522557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH2) = N3.frac (-151889092572525977057451136127500924456052560355920192344676659483303021065348137006903522557) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-151889092572525977057451136127500924456052560355920192344676659483303021065348137006903522557 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH2)) = N3.frac (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH2)) = q11EdgeS000G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 1 4 q11EdgeS000G014082P04AtanH2 q11EdgeS000G014082P04AtanH1 q11EdgeS000G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb9caac6d43f3d9a : q11EdgeS000G014082P04AtanH0 = N3.frac (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanH0_exact : hsum (-q11EdgeS000G014082P04AtanDown ^ 2) 0 6 = q11EdgeS000G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge8 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (-71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P04AtanH0 = N3.frac (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb9caac6d43f3d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P04AtanH1 = N3.frac (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b337b8f4fc0a7490
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-71464477174870919049 : Int) * (3211868585962713600670715759385670482078355440394367069226134013035435225411595407771949615489289 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-76511503083405760154877112918471609986829229803333671946840190123907740306720626541152760933240628049995711081855387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH1) = N3.frac (-76511503083405760154877112918471609986829229803333671946840190123907740306720626541152760933240628049995711081855387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-76511503083405760154877112918471609986829229803333671946840190123907740306720626541152760933240628049995711081855387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH1)) = N3.frac (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P04AtanDown ^ 2)) * q11EdgeS000G014082P04AtanH1)) = q11EdgeS000G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P04AtanDown ^ 2) 0 5 q11EdgeS000G014082P04AtanH1 q11EdgeS000G014082P04AtanH0 q11EdgeS000G014082P04AtanH1_exact hBridge33
theorem q11EdgeS000G014082P04AtanP0_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_940a3e01bc899992 : q11EdgeS000G014082P04AtanP1 = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP1_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP1 = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_940a3e01bc899992
  have hBridge2 : q11EdgeS000G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP0 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71464477174870919049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (71464477174870919049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP0 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 0 q11EdgeS000G014082P04AtanP0 q11EdgeS000G014082P04AtanP1 q11EdgeS000G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0975aa976c5f0f0 : q11EdgeS000G014082P04AtanP2 = N3.frac (5107171497877646575272083075041911064401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP2_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP2 = N3.frac (5107171497877646575272083075041911064401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0975aa976c5f0f0
  have hBridge2 : q11EdgeS000G014082P04AtanP1 = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_940a3e01bc899992
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71464477174870919049 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5107171497877646575272083075041911064401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP1 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (5107171497877646575272083075041911064401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5107171497877646575272083075041911064401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5107171497877646575272083075041911064401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP1 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 1 q11EdgeS000G014082P04AtanP1 q11EdgeS000G014082P04AtanP2 q11EdgeS000G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dfe6073abd7a7cd0 : q11EdgeS000G014082P04AtanP3 = N3.frac (364981340938228396067382559229458451863187805302124696674649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP3_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP3 = N3.frac (364981340938228396067382559229458451863187805302124696674649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfe6073abd7a7cd0
  have hBridge2 : q11EdgeS000G014082P04AtanP2 = N3.frac (5107171497877646575272083075041911064401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0975aa976c5f0f0
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5107171497877646575272083075041911064401 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (364981340938228396067382559229458451863187805302124696674649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP2 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (364981340938228396067382559229458451863187805302124696674649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364981340938228396067382559229458451863187805302124696674649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (364981340938228396067382559229458451863187805302124696674649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP2 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 2 q11EdgeS000G014082P04AtanP2 q11EdgeS000G014082P04AtanP3 q11EdgeS000G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9ccc127306ca052 : q11EdgeS000G014082P04AtanP4 = N3.frac (26083200708733804157108758912427136719961468810570546360709250763469224769488801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP4_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP4 = N3.frac (26083200708733804157108758912427136719961468810570546360709250763469224769488801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9ccc127306ca052
  have hBridge2 : q11EdgeS000G014082P04AtanP3 = N3.frac (364981340938228396067382559229458451863187805302124696674649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfe6073abd7a7cd0
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364981340938228396067382559229458451863187805302124696674649 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (26083200708733804157108758912427136719961468810570546360709250763469224769488801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP3 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (26083200708733804157108758912427136719961468810570546360709250763469224769488801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26083200708733804157108758912427136719961468810570546360709250763469224769488801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (26083200708733804157108758912427136719961468810570546360709250763469224769488801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP3 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 3 q11EdgeS000G014082P04AtanP3 q11EdgeS000G014082P04AtanP4 q11EdgeS000G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1849ae19766f626 : q11EdgeS000G014082P04AtanP5 = N3.frac (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP5_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP5 = N3.frac (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1849ae19766f626
  have hBridge2 : q11EdgeS000G014082P04AtanP4 = N3.frac (26083200708733804157108758912427136719961468810570546360709250763469224769488801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e9ccc127306ca052
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26083200708733804157108758912427136719961468810570546360709250763469224769488801 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP4 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP4 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 4 q11EdgeS000G014082P04AtanP4 q11EdgeS000G014082P04AtanP5 q11EdgeS000G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35343c64eca10c84 : q11EdgeS000G014082P04AtanP6 = N3.frac (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanP6_exact : (q11EdgeS000G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P04AtanP6 = N3.frac (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35343c64eca10c84
  have hBridge2 : q11EdgeS000G014082P04AtanP5 = N3.frac (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1849ae19766f626
  have hBridge3 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8453666493 : Int) * (8453666493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (71464477174870919049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P04AtanDown ^ 2) = (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanDown) := pow_two q11EdgeS000G014082P04AtanDown
  have hBridge10 : (q11EdgeS000G014082P04AtanDown ^ 2) = N3.frac (71464477174870919049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1864022301696883925984011781843279583963444934166473562044760283020467798231030971890138804783070249 : Int) * (71464477174870919049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P04AtanP5 * (q11EdgeS000G014082P04AtanDown ^ 2)) = N3.frac (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P04AtanP5 * (q11EdgeS000G014082P04AtanDown ^ 2)) = q11EdgeS000G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P04AtanDown ^ 2) 5 q11EdgeS000G014082P04AtanP5 q11EdgeS000G014082P04AtanP6 q11EdgeS000G014082P04AtanP5_exact hBridge19
def q11EdgeS000G014082P04AtanSeries : QI := ⟨((32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Rat) / (5005 * 2 ^ 507)), ((32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G014082P04AtanShifted : QI := ⟨((32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Rat) / (5005 * 2 ^ 507)), ((32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G014082P04AtanPositive : QI := ⟨((62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G014082P04AtanValue : QI := ⟨((106887676601 : Rat) / 68719476736), ((855101412809 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_890257367b867f21 : q11EdgeS000G014082P04AtanSeries.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73bdacf788991d34 : q11EdgeS000G014082P04AtanSeries.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanSeries_exact : atser q11EdgeS000G014082P04AtanRatio = q11EdgeS000G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P04AtanRatio q11EdgeS000G014082P04AtanDown q11EdgeS000G014082P04AtanUp q11EdgeS000G014082P04AtanH0 q11EdgeS000G014082P04AtanP6 q11EdgeS000G014082P04AtanSeries
    q11EdgeS000G014082P04AtanDown_exact q11EdgeS000G014082P04AtanUp_exact q11EdgeS000G014082P04AtanH0_exact q11EdgeS000G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04AtanDown = N3.frac (8453666493) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P04AtanUp = N3.frac (16907332987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P04AtanH0 = N3.frac (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb9caac6d43f3d9a
  have hBridge7 : q11EdgeS000G014082P04AtanP6 = N3.frac (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35343c64eca10c84
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8453666493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8453666493 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8453666493 : Int) * (970788921176076562030400670954620172547177946394465272226299109290490676709384548838706367759431080761425317970078090853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (8206725774721816585639034199413790876203956667143441232471588293604766037227019659169694082593638012175638137445519933237415888529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) = N3.frac (8206725774721816585639034199413790876203956667143441232471588293604766037227019659169694082593638012175638137445519933237415888529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8453666493 : Int) * (133211379233067315325720556707567503403703571470452441703650376774557665862604707131500353626439471251638664518559273201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) = N3.frac (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat)) = N3.frac (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8206725774721816585639034199413790876203956667143441232471588293604766037227019659169694082593638012175638137445519933237415888529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) - ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat))) = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8206725774721816585639034199413790876203956667143441232471588293604766037227019659169694082593638012175638137445519933237415888529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1126124573108897201182509251320069803059552334244194545980185025925903554798991354381642684269482397012614549583812504493726554093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (32244298721563742784485968208747971458180602623958591059687659276625568710670620161938547844181931827978932722731580765263262838896745929093472514240854893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) + ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat))) = N3.frac (32244298721563742784485968208747971458180602623958591059687659276625568710670620161938547844181931827978932722731580765263262838896745929093472514240854893) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16907332987 : Int) * 549755813888 - (8453666493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G014082P04AtanUp - q11EdgeS000G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((32244298721563742784485968208747971458180602623958591059687659276625568710670620161938547844181931827978932722731580765263262838896745929093472514240854893 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) + ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P04AtanUp - q11EdgeS000G014082P04AtanDown)) = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P04AtanSeries.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_890257367b867f21
  have hBridge52 : q11EdgeS000G014082P04AtanSeries.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73bdacf788991d34
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) - ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat))) = q11EdgeS000G014082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanH0) + ((q11EdgeS000G014082P04AtanDown * q11EdgeS000G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P04AtanUp - q11EdgeS000G014082P04AtanDown)) = q11EdgeS000G014082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_146f6819aa5b1d80 : q11EdgeS000G014082P04AtanShifted.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3f4c93e75abaaf7 : q11EdgeS000G014082P04AtanShifted.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanShifted_exact : atanS q11EdgeS000G014082P04AtanReduced = q11EdgeS000G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P04AtanReduced q11EdgeS000G014082P04AtanRatio q11EdgeS000G014082P04AtanIndex q11EdgeS000G014082P04AtanSeries q11EdgeS000G014082P04AtanShifted
    q11EdgeS000G014082P04AtanIndex_exact q11EdgeS000G014082P04AtanRatio_exact q11EdgeS000G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04AtanSeries.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_890257367b867f21
  have hBridge5 : q11EdgeS000G014082P04AtanSeries.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73bdacf788991d34
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P04AtanSeries.lo) = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P04AtanSeries.hi) = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P04AtanShifted.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_146f6819aa5b1d80
  have hBridge17 : q11EdgeS000G014082P04AtanShifted.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3f4c93e75abaaf7
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P04AtanSeries.lo) = q11EdgeS000G014082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P04AtanSeries.hi) = q11EdgeS000G014082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_71bbb8b316a39afa : q11EdgeS000G014082P04AtanPositive.lo = N3.frac (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18283aa5d9740271 : q11EdgeS000G014082P04AtanPositive.hi = N3.frac (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P04AtanPositive_exact : atanP q11EdgeS000G014082P04AtanMagnitude = q11EdgeS000G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P04AtanMagnitude q11EdgeS000G014082P04AtanReduced q11EdgeS000G014082P04AtanShifted q11EdgeS000G014082P04AtanPositive
    q11EdgeS000G014082P04AtanReduced_exact q11EdgeS000G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04AtanMagnitude = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (8281443249444732706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8154098421894732706738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P04AtanShifted.lo = N3.frac (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_146f6819aa5b1d80
  have hBridge24 : q11EdgeS000G014082P04AtanShifted.hi = N3.frac (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3f4c93e75abaaf7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (32244298723471012254008861411636752480533483161101136677856382495625822688078455312425965682158266306230004172396489675207432778788312960132881433669319533 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P04AtanShifted.hi) = N3.frac (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (32244298721563742784485101092826677607335692091835074605939303421328200680870215419468584898444736604636058857864693263817563125693566393465012344794203283 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P04AtanShifted.lo) = N3.frac (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P04AtanPositive.lo = N3.frac (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71bbb8b316a39afa
  have hBridge46 : q11EdgeS000G014082P04AtanPositive.hi = N3.frac (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18283aa5d9740271
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P04AtanShifted.hi) = q11EdgeS000G014082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P04AtanShifted.lo) = q11EdgeS000G014082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P04AtanValue_exact : atanI q11EdgeS000G014082P04AtanArgument = q11EdgeS000G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P04AtanArgument q11EdgeS000G014082P04AtanMagnitude q11EdgeS000G014082P04AtanPositive q11EdgeS000G014082P04AtanValue
    q11EdgeS000G014082P04AtanMagnitude_exact q11EdgeS000G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04AtanArgument = N3.frac (8281443249444732706739) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (8281443249444732706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281443249444732706739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P04AtanPositive.lo = N3.frac (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71bbb8b316a39afa
  have hBridge10 : q11EdgeS000G014082P04AtanPositive.hi = N3.frac (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18283aa5d9740271
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710202825616 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36268615660533156358721322159731051099701611791326691388274103337288954747462865595329106187785321160739466787638174056014034860700146808123500024673971749133473697234944 rfl
  have hInt13 : (62214234084909644572108205352280890682103628907485444310496974384901931663436279334019940528692523984160690942818712772302047943071497314198593341466274797029835801139719 : Int) * 1099511627776 < ((1710202825616 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3729724164955588903524806826162830142594026491011050973454102954999008267687027342148351849546588767337163715434184721820760962083438133848934742378828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P04AtanPositive.lo) = N3.frac (1710202825616) 1099511627776 := root129_rdn_cert (1710202825616 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710202825618 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36268615880444539746910744968902355618515767107013962708950321795332192336897862161709329219614697684940407666989449951940693400368203340484266731425543023354471207927807 rfl
  have hInt17 : (62214234084946022850459208715203997762777305213373510176515220594545920599686605849279548159619743055278016459982373443680671712444287593322368705484579552069592994506233 : Int) * 1099511627776 ≤ (1710202825618 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3729723945044205515335384016991525623779871175323779652777884496955770678252030775768128817717212243136222836082908825894102422415381601488168035627256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G014082P04AtanPositive.hi) = N3.frac (1710202825618) 1099511627776 := root129_rup_cert (1710202825618 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P04AtanValue.lo = N3.frac (106887676601) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G014082P04AtanValue.hi = N3.frac (855101412809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710202825616 : Int) * 68719476736 = (106887676601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P04AtanPositive.lo) = q11EdgeS000G014082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710202825618 : Int) * 549755813888 = (855101412809 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P04AtanPositive.hi) = q11EdgeS000G014082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P04 : EV := ⟨⟨((-858561499059 : Rat) / 1099511627776), ((-858561497821 : Rat) / 1099511627776)⟩, ⟨((1109569680485 : Rat) / 2199023255552), ((1109569681979 : Rat) / 2199023255552)⟩, ⟨((106887676601 : Rat) / 68719476736), ((855101412809 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G014082P04AtU_exact : edge q11EdgeS000G014082P04U q11EdgeS000G014082Y = q11EdgeS000G014082P04 := by
  refine q11Edge082_exact q11EdgeS000G014082P04U q11EdgeS000G014082Y q11EdgeS000G014082P04LogArgument q11EdgeS000G014082P04AtanArgument q11EdgeS000G014082P04LogValue q11EdgeS000G014082P04AtanValue q11EdgeS000G014082P04
    q11EdgeS000G014082P04LogArgument_exact q11EdgeS000G014082P04AtanArgument_exact q11EdgeS000G014082P04LogValue_exact q11EdgeS000G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P04U = N3.frac (8281443249444732706739) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (8281443249444732706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281443249444732706739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P04LogValue.lo = N3.frac (1109569680485) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082P04LogValue.hi = N3.frac (1109569681979) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109569680485 : Int) * (2199023255552 : Int) = (1109569680485 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) = N3.frac (1109569680485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109569681979 : Int) * (2199023255552 : Int) = (1109569681979 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) = N3.frac (1109569681979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P04AtanValue.lo = N3.frac (106887676601) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G014082P04AtanValue.hi = N3.frac (855101412809) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109569680485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089453575067 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089453575067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281443249444732706739 : Int) * (-1089453575067 : Int) * (10996476317105228023692903055360000 : Int) = (-9022247954822037509989027233276513 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9022247954822037509989027233276513) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (106887676601 : Int) * (536937320171153712094380032 : Int) = (21268113662460179933671875 : Int) * 1000123694857868761 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.lo) = N3.frac (21268113662460179933671875) (536937320171153712094380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536937320171153712094380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9022247954822037509989027233276513 : Int) * 536937320171153712094380032 + (21268113662460179933671875 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (-8586676987014853024947427233276513 : Int) * 10996476317105228023692903055360000 * 536937320171153712094380032 := rfl
  have hBridge57 : ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.lo)) = N3.frac (-8586676987014853024947427233276513) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109569681979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089453573573 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089453573573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281443249444732706739 : Int) * (-1089453573573 : Int) * (10996476317105228023692903055360000 : Int) = (-9022247942449561295318596569408447 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9022247942449561295318596569408447) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (855101412809 : Int) * (4295498561369229696755040256 : Int) = (170144909299880415762421875 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.hi) = N3.frac (170144909299880415762421875) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9022247942449561295318596569408447 : Int) * 4295498561369229696755040256 + (170144909299880415762421875 : Int) * 10996476317105228023692903055360000) * (10996476317105228023692903055360000 : Int) = (-8586676974641867430966796569408447 : Int) * 10996476317105228023692903055360000 * 4295498561369229696755040256 := rfl
  have hBridge77 : ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.hi)) = N3.frac (-8586676974641867430966796569408447) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-858561499059 : Int) * 10996476317105228023692903055360000 ≤ (-8586676987014853024947427233276513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1235750918451562186271982367014912 rfl
  have hInt80 : (-8586676987014853024947427233276513 : Int) * 1099511627776 < ((-858561499059 : Int)+1) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9760725398653665837420920688345087 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.lo))) = N3.frac (-858561499059) 1099511627776 := root129_rdn_cert (-858561499059 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-858561497821 : Int)-1) * 10996476317105228023692903055360000 < (-8586676974641867430966796569408447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2836077545925945522787659051696127 rfl
  have hInt84 : (-8586676974641867430966796569408447 : Int) * 1099511627776 ≤ (-858561497821 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8160398771179282500905244003663872 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.hi))) = N3.frac (-858561497821) 1099511627776 := root129_rup_cert (-858561497821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P04.g.lo = N3.frac (-858561499059) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-858561499059 : Int) * 1099511627776 = (-858561499059 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.lo))) = q11EdgeS000G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P04.g.hi = N3.frac (-858561497821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-858561497821 : Int) * 1099511627776 = (-858561497821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P04AtanValue.hi))) = q11EdgeS000G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P04.l.lo = N3.frac (1109569680485) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109569680485 : Int) * 2199023255552 = (1109569680485 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.lo) = q11EdgeS000G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P04.l.hi = N3.frac (1109569681979) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109569681979 : Int) * 2199023255552 = (1109569681979 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P04LogValue.hi) = q11EdgeS000G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P04.a.lo = N3.frac (106887676601) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106887676601 : Int) * 68719476736 = (106887676601 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G014082P04AtanValue.lo = q11EdgeS000G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P04.a.hi = N3.frac (855101412809) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855101412809 : Int) * 549755813888 = (855101412809 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G014082P04AtanValue.hi = q11EdgeS000G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P04_exact : edge (q11EdgeS000G014082X - pinnedEdge 4) q11EdgeS000G014082Y = q11EdgeS000G014082P04 := by
  rw [q11EdgeS000G014082P04U_exact]
  exact q11EdgeS000G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
