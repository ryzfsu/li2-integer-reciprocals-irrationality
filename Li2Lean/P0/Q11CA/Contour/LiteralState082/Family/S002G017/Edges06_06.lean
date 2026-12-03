/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082P06U : Rat := ((437482406288560032489 : Rat) / 314254124249208805000)
def q11EdgeS002G017082P06LogArgument : Rat := ((194265481741802427629624919418052735535121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082P06AtanArgument : Rat := ((437482406288560032489 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082P06U_exact : q11EdgeS002G017082X - pinnedEdge 6 = q11EdgeS002G017082P06U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (32 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (437482406288560032489 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 6) = N3.frac (437482406288560032489) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P06U = N3.frac (437482406288560032489) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (437482406288560032489 : Int) * 314254124249208805000 = (437482406288560032489 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 6) = q11EdgeS002G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P06LogArgument_exact : q11EdgeS002G017082P06U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P06LogArgument := by
  have hBridge1 : q11EdgeS002G017082P06U = N3.frac (437482406288560032489) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (437482406288560032489 : Int) * (437482406288560032489 : Int) * (98755654607637165478828668489528025000000 : Int) = (191390855812028710660718669418052735535121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082P06U * q11EdgeS002G017082P06U) = N3.frac (191390855812028710660718669418052735535121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06U ^ 2) = (q11EdgeS002G017082P06U * q11EdgeS002G017082P06U) := pow_two q11EdgeS002G017082P06U
  have hBridge8 : (q11EdgeS002G017082P06U ^ 2) = N3.frac (191390855812028710660718669418052735535121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((191390855812028710660718669418052735535121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P06U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P06LogArgument = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 = (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P06U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P06AtanArgument_exact : q11EdgeS002G017082P06U / q11EdgeS002G017082Y = q11EdgeS002G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P06U = N3.frac (437482406288560032489) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (437482406288560032489 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (437482406288560032489 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P06U / q11EdgeS002G017082Y) = N3.frac (437482406288560032489) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P06AtanArgument = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (437482406288560032489 : Int) * 53615538137500000000 = (437482406288560032489 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P06U / q11EdgeS002G017082Y) = q11EdgeS002G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P06LogK : Int := 1
def q11EdgeS002G017082P06LogDown : Rat := ((1081442662191 : Rat) / 1099511627776)
def q11EdgeS002G017082P06LogUp : Rat := ((67590166387 : Rat) / 68719476736)
def q11EdgeS002G017082P06LogY : Rat := ((-18068965585 : Rat) / 2180954289967)
theorem q11EdgeS002G017082P06LogK_exact : logRed q11EdgeS002G017082P06LogArgument = q11EdgeS002G017082P06LogK := by
  have hBridge1 : q11EdgeS002G017082P06LogArgument = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5733423745027539871475909858799972688719 : Int) * 194265481741802427629624919418052735535121 + (11278405578727529333065895885207366050465 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P06LogArgument.num = (194265481741802427629624919418052735535121 : Int) ∧ q11EdgeS002G017082P06LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (-5733423745027539871475909858799972688719) (11278405578727529333065895885207366050465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 194265481741802427629624919418052735535121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194265481741802427629624919418052735535121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194265481741802427629624919418052735535121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197511309215274330957657336979056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194265481741802427629624919418052735535121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (194265481741802427629624919418052735535121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197511309215274330957657336979056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197511309215274330957657336979056049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194265481741802427629624919418052735535121 : Int) * 3 ≤ (4 : Int) * 197511309215274330957657336979056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207248791635690040941754589662065993394637 rfl
  have hBridge42 : (q11EdgeS002G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197511309215274330957657336979056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197511309215274330957657336979056049999999 rfl
  have hInt45 : (2 : Int) * 197511309215274330957657336979056050000000 ≤ (194265481741802427629624919418052735535121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187773826794858620973560084296046106605363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194265481741802427629624919418052735535121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G017082P06LogDown_exact : rdn (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK) = q11EdgeS002G017082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogArgument = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197511309215274330957657336979056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194265481741802427629624919418052735535121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK) = N3.frac (194265481741802427629624919418052735535121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197511309215274330957657336979056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081442662191 : Int) * 197511309215274330957657336979056050000000 ≤ (194265481741802427629624919418052735535121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21931356001975390302029566225723577120896 rfl
  have hInt18 : (194265481741802427629624919418052735535121 : Int) * 1099511627776 < ((1081442662191 : Int)+1) * 197511309215274330957657336979056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175579953213298940655627770753332472879103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK)) = N3.frac (1081442662191) 1099511627776 := root129_rdn_cert (1081442662191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P06LogDown = N3.frac (1081442662191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081442662191 : Int) * 1099511627776 = (1081442662191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK)) = q11EdgeS002G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P06LogUp_exact : rup (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK) = q11EdgeS002G017082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogArgument = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197511309215274330957657336979056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194265481741802427629624919418052735535121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (194265481741802427629624919418052735535121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK) = N3.frac (194265481741802427629624919418052735535121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197511309215274330957657336979056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081442662192 : Int)-1) * 197511309215274330957657336979056050000000 < (194265481741802427629624919418052735535121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21931356001975390302029566225723577120895 rfl
  have hInt18 : (194265481741802427629624919418052735535121 : Int) * 1099511627776 ≤ (1081442662192 : Int) * 197511309215274330957657336979056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175579953213298940655627770753332472879104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK)) = N3.frac (1081442662192) 1099511627776 := root129_rup_cert (1081442662192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P06LogUp = N3.frac (67590166387) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081442662192 : Int) * 68719476736 = (67590166387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P06LogArgument / pow2z q11EdgeS002G017082P06LogK)) = q11EdgeS002G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P06LogY_exact : logCoordinate q11EdgeS002G017082P06LogDown = q11EdgeS002G017082P06LogY := by
  have hBridge1 : q11EdgeS002G017082P06LogDown = N3.frac (1081442662191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081442662191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18068965585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P06LogDown - (1 : Rat)) = N3.frac (-18068965585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081442662191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2180954289967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P06LogDown + (1 : Rat)) = N3.frac (2180954289967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18068965585 : Int) * 1099511627776 * (2180954289967 : Int) = (-18068965585 : Int) * 1099511627776 * (2180954289967 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P06LogDown - (1 : Rat)) / (q11EdgeS002G017082P06LogDown + (1 : Rat))) = N3.frac (-18068965585) (2180954289967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P06LogDown = ((q11EdgeS002G017082P06LogDown - (1 : Rat)) / (q11EdgeS002G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P06LogDown = N3.frac (-18068965585) (2180954289967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt23 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18068965585 : Int) * 2180954289967 = (-18068965585 : Int) * 2180954289967 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P06LogDown = q11EdgeS002G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P06LogH0 : Rat := ((153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012 : Rat) / 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287)
def q11EdgeS002G017082P06LogH1 : Rat := ((10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101 : Rat) / 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183)
def q11EdgeS002G017082P06LogH2 : Rat := ((6780179992846722028782492001492877519782294204671869716107832217260069424672 : Rat) / 33899237858915015842000064829715207460888478443306499171344926919567829110235)
def q11EdgeS002G017082P06LogH3 : Rat := ((203634776885682458810932080820872685140688302132589 : Rat) / 1425367338984685570589547169128115172526043702753023)
def q11EdgeS002G017082P06LogH4 : Rat := ((4756828741075989046818364 : Rat) / 42809054534329150051749801)
def q11EdgeS002G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P06LogP1 : Rat := ((326487517311914392225 : Rat) / 4756561614925461116861089)
def q11EdgeS002G017082P06LogP2 : Rat := ((106594098960497599965499298727091140450625 : Rat) / 22624878396582310644278526494097066230572122265921)
def q11EdgeS002G017082P06LogP3 : Rat := ((34801642729713376089230264883459141809547166563963809496390625 : Rat) / 107616628123539732831746237554651452256788820454941267210618815617675647969)
def q11EdgeS002G017082P06LogP4 : Rat := ((11362301933200355521530097274377975019549859978998957001607208844290490128062890625 : Rat) / 511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241)
def q11EdgeS002G017082P06LogP5 : Rat := ((3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625 : Rat) / 2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449)
def q11EdgeS002G017082P06LogP6 : Rat := ((1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625 : Rat) / 11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961)
theorem q11EdgeS002G017082P06LogH6_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 6 0 = q11EdgeS002G017082P06LogH6 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P06LogH5_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 5 1 = q11EdgeS002G017082P06LogH5 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4756561614925461116861089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH6)) = q11EdgeS002G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 5 0 q11EdgeS002G017082P06LogH6 q11EdgeS002G017082P06LogH5 q11EdgeS002G017082P06LogH6_exact hBridge32
theorem q11EdgeS002G017082P06LogH4_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 4 2 = q11EdgeS002G017082P06LogH4 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH4 = N3.frac (4756828741075989046818364) (42809054534329150051749801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (1 : Int) * (4756561614925461116861089 : Int) = (29680683391992217475 : Int) * 4756561614925461116861089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH5) = N3.frac (29680683391992217475) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42809054534329150051749801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4756561614925461116861089 + (29680683391992217475 : Int) * 9) * (42809054534329150051749801 : Int) = (4756828741075989046818364 : Int) * 9 * 4756561614925461116861089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH5)) = N3.frac (4756828741075989046818364) (42809054534329150051749801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42809054534329150051749801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42809054534329150051749801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4756828741075989046818364 : Int) * 42809054534329150051749801 = (4756828741075989046818364 : Int) * 42809054534329150051749801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH5)) = q11EdgeS002G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 4 1 q11EdgeS002G017082P06LogH5 q11EdgeS002G017082P06LogH4 q11EdgeS002G017082P06LogH5_exact hBridge32
theorem q11EdgeS002G017082P06LogH3_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 3 3 = q11EdgeS002G017082P06LogH3 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH3 = N3.frac (203634776885682458810932080820872685140688302132589) (1425367338984685570589547169128115172526043702753023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH4 = N3.frac (4756828741075989046818364) (42809054534329150051749801) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42809054534329150051749801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203623905569240795798506738446873596075149100393289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (4756828741075989046818364 : Int) * (203623905569240795798506738446873596075149100393289 : Int) = (1553045205951858917906053428441295077028819900 : Int) * 4756561614925461116861089 * 42809054534329150051749801 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH4) = N3.frac (1553045205951858917906053428441295077028819900) (203623905569240795798506738446873596075149100393289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203623905569240795798506738446873596075149100393289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1425367338984685570589547169128115172526043702753023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203623905569240795798506738446873596075149100393289 + (1553045205951858917906053428441295077028819900 : Int) * 7) * (1425367338984685570589547169128115172526043702753023 : Int) = (203634776885682458810932080820872685140688302132589 : Int) * 7 * 203623905569240795798506738446873596075149100393289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH4)) = N3.frac (203634776885682458810932080820872685140688302132589) (1425367338984685570589547169128115172526043702753023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1425367338984685570589547169128115172526043702753023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1425367338984685570589547169128115172526043702753023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203634776885682458810932080820872685140688302132589 : Int) * 1425367338984685570589547169128115172526043702753023 = (203634776885682458810932080820872685140688302132589 : Int) * 1425367338984685570589547169128115172526043702753023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH4)) = q11EdgeS002G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 3 2 q11EdgeS002G017082P06LogH4 q11EdgeS002G017082P06LogH3 q11EdgeS002G017082P06LogH4_exact hBridge32
theorem q11EdgeS002G017082P06LogH2_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 2 4 = q11EdgeS002G017082P06LogH2 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH2 = N3.frac (6780179992846722028782492001492877519782294204671869716107832217260069424672) (33899237858915015842000064829715207460888478443306499171344926919567829110235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH3 = N3.frac (203634776885682458810932080820872685140688302132589) (1425367338984685570589547169128115172526043702753023) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1425367338984685570589547169128115172526043702753023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6779847571783003168400012965943041492177695688661299834268985383913565822047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (203634776885682458810932080820872685140688302132589 : Int) * (6779847571783003168400012965943041492177695688661299834268985383913565822047 : Int) = (66484212743772076495807109967205520919703202113976367769366669300720525 : Int) * 4756561614925461116861089 * 1425367338984685570589547169128115172526043702753023 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH3) = N3.frac (66484212743772076495807109967205520919703202113976367769366669300720525) (6779847571783003168400012965943041492177695688661299834268985383913565822047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6779847571783003168400012965943041492177695688661299834268985383913565822047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33899237858915015842000064829715207460888478443306499171344926919567829110235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6779847571783003168400012965943041492177695688661299834268985383913565822047 + (66484212743772076495807109967205520919703202113976367769366669300720525 : Int) * 5) * (33899237858915015842000064829715207460888478443306499171344926919567829110235 : Int) = (6780179992846722028782492001492877519782294204671869716107832217260069424672 : Int) * 5 * 6779847571783003168400012965943041492177695688661299834268985383913565822047 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH3)) = N3.frac (6780179992846722028782492001492877519782294204671869716107832217260069424672) (33899237858915015842000064829715207460888478443306499171344926919567829110235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33899237858915015842000064829715207460888478443306499171344926919567829110235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33899237858915015842000064829715207460888478443306499171344926919567829110235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6780179992846722028782492001492877519782294204671869716107832217260069424672 : Int) * 33899237858915015842000064829715207460888478443306499171344926919567829110235 = (6780179992846722028782492001492877519782294204671869716107832217260069424672 : Int) * 33899237858915015842000064829715207460888478443306499171344926919567829110235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH3)) = q11EdgeS002G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 2 3 q11EdgeS002G017082P06LogH3 q11EdgeS002G017082P06LogH2 q11EdgeS002G017082P06LogH3_exact hBridge32
theorem q11EdgeS002G017082P06LogH1_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 1 5 = q11EdgeS002G017082P06LogH1 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH1 = N3.frac (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101) (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH2 = N3.frac (6780179992846722028782492001492877519782294204671869716107832217260069424672) (33899237858915015842000064829715207460888478443306499171344926919567829110235) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33899237858915015842000064829715207460888478443306499171344926919567829110235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (6780179992846722028782492001492877519782294204671869716107832217260069424672 : Int) * (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) = (442728826558487951682257699166195964797082859939213650905181408584000477663545705756374459995040 : Int) * 4756561614925461116861089 * 33899237858915015842000064829715207460888478443306499171344926919567829110235 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH2) = N3.frac (442728826558487951682257699166195964797082859939213650905181408584000477663545705756374459995040) (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 + (442728826558487951682257699166195964797082859939213650905181408584000477663545705756374459995040 : Int) * 3) * (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) = (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101 : Int) * 3 * 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH2)) = N3.frac (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101) (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101 : Int) * 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 = (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101 : Int) * 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH2)) = q11EdgeS002G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 1 4 q11EdgeS002G017082P06LogH2 q11EdgeS002G017082P06LogH1 q11EdgeS002G017082P06LogH2_exact hBridge32
theorem q11EdgeS002G017082P06LogH0_exact : hsum (q11EdgeS002G017082P06LogY ^ 2) 0 6 = q11EdgeS002G017082P06LogH0 := by
  have hBridge1 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt2 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge6 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge8 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P06LogH0 = N3.frac (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012) (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P06LogH1 = N3.frac (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101) (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183) := rfl
  have hInt19 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (326487517311914392225 : Int) * (10750030300489434392745722210600841803048871921618484885925269355187644185006429723145030542657538101 : Int) * (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) = (3509750703834648487199449705558113810675474246411599789111266990850133866735009556140454437573379413170473150088195664725 : Int) * 4756561614925461116861089 * 32248762714988627714382119858705026821252224516275637016823092521337180553586298532317822504592629183 := rfl
  have hBridge23 : ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH1) = N3.frac (3509750703834648487199449705558113810675474246411599789111266990850133866735009556140454437573379413170473150088195664725) (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 + (3509750703834648487199449705558113810675474246411599789111266990850133866735009556140454437573379413170473150088195664725 : Int) * 1) * (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) = (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012 : Int) * 1 * 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH1)) = N3.frac (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012) (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012 : Int) * 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 = (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012 : Int) * 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P06LogY ^ 2) * q11EdgeS002G017082P06LogH1)) = q11EdgeS002G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 0 5 q11EdgeS002G017082P06LogH1 q11EdgeS002G017082P06LogH0 q11EdgeS002G017082P06LogH1_exact hBridge32
theorem q11EdgeS002G017082P06LogP0_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P06LogP0 := by
  have hBridge1 : q11EdgeS002G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P06LogP1_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P06LogP1 := by
  have hBridge1 : q11EdgeS002G017082P06LogP1 = N3.frac (326487517311914392225) (4756561614925461116861089) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (326487517311914392225 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 1 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP0 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326487517311914392225 : Int) * 4756561614925461116861089 = (326487517311914392225 : Int) * 4756561614925461116861089 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP0 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 0 q11EdgeS002G017082P06LogP0 q11EdgeS002G017082P06LogP1 q11EdgeS002G017082P06LogP0_exact hBridge19
theorem q11EdgeS002G017082P06LogP2_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P06LogP2 := by
  have hBridge1 : q11EdgeS002G017082P06LogP2 = N3.frac (106594098960497599965499298727091140450625) (22624878396582310644278526494097066230572122265921) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP1 = N3.frac (326487517311914392225) (4756561614925461116861089) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22624878396582310644278526494097066230572122265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (326487517311914392225 : Int) * (326487517311914392225 : Int) * (22624878396582310644278526494097066230572122265921 : Int) = (106594098960497599965499298727091140450625 : Int) * 4756561614925461116861089 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP1 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (106594098960497599965499298727091140450625) (22624878396582310644278526494097066230572122265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22624878396582310644278526494097066230572122265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22624878396582310644278526494097066230572122265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106594098960497599965499298727091140450625 : Int) * 22624878396582310644278526494097066230572122265921 = (106594098960497599965499298727091140450625 : Int) * 22624878396582310644278526494097066230572122265921 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP1 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 1 q11EdgeS002G017082P06LogP1 q11EdgeS002G017082P06LogP2 q11EdgeS002G017082P06LogP1_exact hBridge19
theorem q11EdgeS002G017082P06LogP3_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P06LogP3 := by
  have hBridge1 : q11EdgeS002G017082P06LogP3 = N3.frac (34801642729713376089230264883459141809547166563963809496390625) (107616628123539732831746237554651452256788820454941267210618815617675647969) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP2 = N3.frac (106594098960497599965499298727091140450625) (22624878396582310644278526494097066230572122265921) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (22624878396582310644278526494097066230572122265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107616628123539732831746237554651452256788820454941267210618815617675647969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106594098960497599965499298727091140450625 : Int) * (326487517311914392225 : Int) * (107616628123539732831746237554651452256788820454941267210618815617675647969 : Int) = (34801642729713376089230264883459141809547166563963809496390625 : Int) * 22624878396582310644278526494097066230572122265921 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP2 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (34801642729713376089230264883459141809547166563963809496390625) (107616628123539732831746237554651452256788820454941267210618815617675647969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107616628123539732831746237554651452256788820454941267210618815617675647969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107616628123539732831746237554651452256788820454941267210618815617675647969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34801642729713376089230264883459141809547166563963809496390625 : Int) * 107616628123539732831746237554651452256788820454941267210618815617675647969 = (34801642729713376089230264883459141809547166563963809496390625 : Int) * 107616628123539732831746237554651452256788820454941267210618815617675647969 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP2 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 2 q11EdgeS002G017082P06LogP2 q11EdgeS002G017082P06LogP3 q11EdgeS002G017082P06LogP2_exact hBridge19
theorem q11EdgeS002G017082P06LogP4_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P06LogP4 := by
  have hBridge1 : q11EdgeS002G017082P06LogP4 = N3.frac (11362301933200355521530097274377975019549859978998957001607208844290490128062890625) (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP3 = N3.frac (34801642729713376089230264883459141809547166563963809496390625) (107616628123539732831746237554651452256788820454941267210618815617675647969) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (107616628123539732831746237554651452256788820454941267210618815617675647969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34801642729713376089230264883459141809547166563963809496390625 : Int) * (326487517311914392225 : Int) * (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 : Int) = (11362301933200355521530097274377975019549859978998957001607208844290490128062890625 : Int) * 107616628123539732831746237554651452256788820454941267210618815617675647969 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP3 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (11362301933200355521530097274377975019549859978998957001607208844290490128062890625) (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11362301933200355521530097274377975019549859978998957001607208844290490128062890625 : Int) * 511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 = (11362301933200355521530097274377975019549859978998957001607208844290490128062890625 : Int) * 511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP3 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 3 q11EdgeS002G017082P06LogP3 q11EdgeS002G017082P06LogP4 q11EdgeS002G017082P06LogP3_exact hBridge19
theorem q11EdgeS002G017082P06LogP5_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P06LogP5 := by
  have hBridge1 : q11EdgeS002G017082P06LogP5 = N3.frac (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625) (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP4 = N3.frac (11362301933200355521530097274377975019549859978998957001607208844290490128062890625) (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11362301933200355521530097274377975019549859978998957001607208844290490128062890625 : Int) * (326487517311914392225 : Int) * (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 : Int) = (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625 : Int) * 511885122460136947847335235852460743194479754226597412965445913037098104025179341782822579437978241 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP4 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625) (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625 : Int) * 2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 = (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625 : Int) * 2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP4 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 4 q11EdgeS002G017082P06LogP4 q11EdgeS002G017082P06LogP5 q11EdgeS002G017082P06LogP4_exact hBridge19
theorem q11EdgeS002G017082P06LogP6_exact : (q11EdgeS002G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P06LogP6 := by
  have hBridge1 : q11EdgeS002G017082P06LogP6 = N3.frac (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625) (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961) := rfl
  have hBridge2 : q11EdgeS002G017082P06LogP5 = N3.frac (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625) (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449) := rfl
  have hBridge3 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hInt4 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge8 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge10 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge9.trans hBridge8
  have hInt11 : (2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3709649749118949439512732941532115977003595385390168685477813561938062643469778069640927070873525390625 : Int) * (326487517311914392225 : Int) * (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 : Int) = (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625 : Int) * 2434813124745306428450288368527156867803829717302299719625689874118383983408301563153788540970567063140939881805246201564449 * 4756561614925461116861089 := rfl
  have hBridge15 : (q11EdgeS002G017082P06LogP5 * (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625) (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625 : Int) * 11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 = (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625 : Int) * 11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 := rfl
  have hBridge19 : (q11EdgeS002G017082P06LogP5 * (q11EdgeS002G017082P06LogY ^ 2)) = q11EdgeS002G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06LogY ^ 2) 5 q11EdgeS002G017082P06LogP5 q11EdgeS002G017082P06LogP6 q11EdgeS002G017082P06LogP5_exact hBridge19
def q11EdgeS002G017082P06LogPositive : QI := ⟨((371952151479 : Rat) / 549755813888), ((46494018935 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082P06LogPositive_exact : logPos q11EdgeS002G017082P06LogArgument q11EdgeS002G017082P06LogK = q11EdgeS002G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P06LogArgument q11EdgeS002G017082P06LogK q11EdgeS002G017082P06LogDown q11EdgeS002G017082P06LogUp q11EdgeS002G017082P06LogY q11EdgeS002G017082P06LogH0 q11EdgeS002G017082P06LogP6 q11EdgeS002G017082P06LogPositive
    q11EdgeS002G017082P06LogDown_exact q11EdgeS002G017082P06LogUp_exact q11EdgeS002G017082P06LogY_exact q11EdgeS002G017082P06LogH0_exact q11EdgeS002G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06LogDown = N3.frac (1081442662191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P06LogUp = N3.frac (67590166387) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G017082P06LogY = N3.frac (-18068965585) (2180954289967) := rfl
  have hBridge7 : q11EdgeS002G017082P06LogH0 = N3.frac (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012) (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287) := rfl
  have hBridge8 : q11EdgeS002G017082P06LogP6 = N3.frac (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625) (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081442662191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081442662190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2180954289967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180954289966 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18068965585 : Int) * 1 < (0 : Int) * 2180954289967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18068965584 rfl
  have hBridge16 : q11EdgeS002G017082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P06LogY) = N3.frac (18068965585) (2180954289967) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18068965585) (2180954289967))
  have hInt18 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18068965585 : Int) * (153396736609658139640855366666916440785451947664291293936207573336449041088589733488244818535583298357292383026880598894225012 : Int) * (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) = (-2771720354651222503785739880267069326623021611017300523548453828032661349535978830583417628174024715918703102695343671323940797074212020 : Int) * 2180954289967 * 153393226858954304992368167217210882671641272190044882336418462069458190954722998478688678081145724977879212553730510698560287 := rfl
  have hBridge22 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0) = N3.frac (-2771720354651222503785739880267069326623021611017300523548453828032661349535978830583417628174024715918703102695343671323940797074212020) (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2771720354651222503785739880267069326623021611017300523548453828032661349535978830583417628174024715918703102695343671323940797074212020 : Int) * (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) = (-5543440709302445007571479760534138653246043222034601047096907656065322699071957661166835256348049431837406205390687342647881594148424040 : Int) * 1 * 334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) = N3.frac (-5543440709302445007571479760534138653246043222034601047096907656065322699071957661166835256348049431837406205390687342647881594148424040) (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25258370209399794542105370752495090261158783406990367257460091396077171959507861475354881897612439733556005074798293879903173926663623392730337559958509576466287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18068965585 : Int) * (1211154336686611887019114711621045216694659372733982781606594418447123181150677309029972052695263817118676500184902587890625 : Int) * (25258370209399794542105370752495090261158783406990367257460091396077171959507861475354881897612439733556005074798293879903173926663623392730337559958509576466287 : Int) = (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 2180954289967 * 11581338648680242958008908462776349265178961147664068179683401638833395363636604929649804746843586203818074252039592416318124886699079563924013824961 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) = N3.frac (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625) (25258370209399794542105370752495090261158783406990367257460091396077171959507861475354881897612439733556005074798293879903173926663623392730337559958509576466287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2180954289967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18068965585 : Int) * (-18068965585 : Int) * (4756561614925461116861089 : Int) = (326487517311914392225 : Int) * 2180954289967 * 2180954289967 := rfl
  have hBridge37 : (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) = N3.frac (326487517311914392225) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P06LogY ^ 2) = (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogY) := pow_two q11EdgeS002G017082P06LogY
  have hBridge39 : (q11EdgeS002G017082P06LogY ^ 2) = N3.frac (326487517311914392225) (4756561614925461116861089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4756561614925461116861089 - (326487517311914392225 : Int) * 1) * (4756561614925461116861089 : Int) = (4756235127408149202468864 : Int) * 1 * 4756561614925461116861089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2)) = N3.frac (4756235127408149202468864) (4756561614925461116861089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25258370209399794542105370752495090261158783406990367257460091396077171959507861475354881897612439733556005074798293879903173926663623392730337559958509576466287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4756561614925461116861089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25256636490119225233707655158123036990527653693797836196422728895936856630455879959242781923726501375391241510689111864018699065736705687215342255439299175514112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4756235127408149202468864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 4756561614925461116861089 * (25256636490119225233707655158123036990527653693797836196422728895936856630455879959242781923726501375391241510689111864018699065736705687215342255439299175514112 : Int) = (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 25258370209399794542105370752495090261158783406990367257460091396077171959507861475354881897612439733556005074798293879903173926663623392730337559958509576466287 * (4756235127408149202468864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))) = N3.frac (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625) (25256636490119225233707655158123036990527653693797836196422728895936856630455879959242781923726501375391241510689111864018699065736705687215342255439299175514112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25256636490119225233707655158123036990527653693797836196422728895936856630455879959242781923726501375391241510689111864018699065736705687215342255439299175514112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * (12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 : Int) = (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 1 * 25256636490119225233707655158123036990527653693797836196422728895936856630455879959242781923726501375391241510689111864018699065736705687215342255439299175514112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2)))) = N3.frac (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625) (12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G017082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G017082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67590166387 : Int) * 1099511627776 - (1081442662191 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081442662191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081442662191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081442662191 : Int) = (1 : Int) * 1099511627776 * (1081442662191 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) / q11EdgeS002G017082P06LogDown) = N3.frac (1) (1081442662191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5543440709302445007571479760534138653246043222034601047096907656065322699071957661166835256348049431837406205390687342647881594148424040 : Int) * 12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 - (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529) * (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) = (-1464772634904924195357360136058896835303277229708934593795046720285458108471338561349911268242735706228202552017508080252432738671864839269461234503231793378295 : Int) * 334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 * 12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) = N3.frac (-1464772634904924195357360136058896835303277229708934593795046720285458108471338561349911268242735706228202552017508080252432738671864839269461234503231793378295) (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1464772634904924195357360136058896835303277229708934593795046720285458108471338561349911268242735706228202552017508080252432738671864839269461234503231793378295 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392) * (42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000 : Int) = (28518776737467090938338735486436246955392392799855997843660559047281302081222290967635779893596884569646775767584071549458740326066166889812529734186190292442208213256191500957 : Int) * 88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogK : Rat) * L2.lo)) = N3.frac (28518776737467090938338735486436246955392392799855997843660559047281302081222290967635779893596884569646775767584071549458740326066166889812529734186190292442208213256191500957) (42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5543440709302445007571479760534138653246043222034601047096907656065322699071957661166835256348049431837406205390687342647881594148424040 : Int) * 12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 + (21884306027713893116800291961447865582184667659228022240832125555974157902467308996302974753662528404013099542589250997173140869140625 : Int) * 334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529) * (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) = (-1464772634904924195357359829678612447308773594504847133524928569700110879279027189700153484604525071685876603775861528977035082488471243019947274079259625409545 : Int) * 334543616169917639900728279487065286879234734795771919441885586968485310290050198992253687085707010628988014796610398797642847903228740529 * 12628318245059612616853827579061518495263826846898918098211364447968428315227939979621390961863250687695620755344555932009349532868352843607671127719649587757056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) = N3.frac (-1464772634904924195357359829678612447308773594504847133524928569700110879279027189700153484604525071685876603775861528977035082488471243019947274079259625409545) (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081442662191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1464772634904924195357359829678612447308773594504847133524928569700110879279027189700153484604525071685876603775861528977035082488471243019947274079259625409545 : Int) * 1081442662191 + (1 : Int) * 88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392) * (29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464 : Int) = (-488257544941061058009708424792788892982428307508002985368420719524631066192085174586706158794787944909933426082287654417484592448061910567392541654189717111811 : Int) * 88398227715417288317976793053430629466846787928292426687479551135778998206595579857349736733042754813869345287411891524065446730078469905253697894037547114299392 * 1081442662191 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) / q11EdgeS002G017082P06LogDown)) = N3.frac (-488257544941061058009708424792788892982428307508002985368420719524631066192085174586706158794787944909933426082287654417484592448061910567392541654189717111811) (29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-488257544941061058009708424792788892982428307508002985368420719524631066192085174586706158794787944909933426082287654417484592448061910567392541654189717111811 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464) * (14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000 : Int) = (9506258912502022698233221195895941355970547428964290914056310665887822240006455188764712471243772684790234105594024449969028552199269139670606519918247613290767278153210650401 : Int) * 29466075905139096105992264351143543155615595976097475562493183711926332735531859952449912244347584937956448429137297174688482243359489968417899298012515704766464 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) / q11EdgeS002G017082P06LogDown)) + ((q11EdgeS002G017082P06LogK : Rat) * L2.hi)) = N3.frac (9506258912502022698233221195895941355970547428964290914056310665887822240006455188764712471243772684790234105594024449969028552199269139670606519918247613290767278153210650401) (14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743904302958 : Int) * 42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000 ≤ (28518776737467090938338735486436246955392392799855997843660559047281302081222290967635779893596884569646775767584071549458740326066166889812529734186190292442208213256191500957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26014069883151021301125623191095759057059479008462841405964371935581773826333854514196112127912008635527431420275413679479860310273356598629559442670007797231658527607731781632 rfl
  have hInt115 : (28518776737467090938338735486436246955392392799855997843660559047281302081222290967635779893596884569646775767584071549458740326066166889812529734186190292442208213256191500957 : Int) * 1099511627776 < ((743904302958 : Int)+1) * 42151559694012302550304790999141039594100374187608922332515502517594813445375242165255421034356477171835587161737390291245196690596804573656891772288106496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16137489810861281249179167808045280537040895179146080926551130582013039619041387651059308906444468536308155741461976611765336380323447975027332329618098698768341472392268218367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogK : Rat) * L2.lo))) = N3.frac (743904302958) 1099511627776 := root129_rdn_cert (743904302958 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743904302960 : Int)-1) * 14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000 < (9506258912502022698233221195895941355970547428964290914056310665887822240006455188764712471243772684790234105594024449969028552199269139670606519918247613290767278153210650401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8906115608540815974681108688393543696242145138623285371143464233395178299570398339507448743320013848883117065358974788949164450427255346348994590478528106233605343023177138175 rfl
  have hInt119 : (9506258912502022698233221195895941355970547428964290914056310665887822240006455188764712471243772684790234105594024449969028552199269139670606519918247613290767278153210650401 : Int) * 1099511627776 ≤ (743904302960 : Int) * 14050519898004100850101596999713679864700124729202974110838500839198271148458414055085140344785492390611862387245796763748398896865601524552297257429368832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5144404289463284875420488311320136168457979590579688739695036605803092848888015715577691601465478541728745321886821974799234446438346178203302666950840725766394656976822861824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) / q11EdgeS002G017082P06LogDown)) + ((q11EdgeS002G017082P06LogK : Rat) * L2.hi))) = N3.frac (743904302960) 1099511627776 := root129_rup_cert (743904302960 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P06LogPositive.lo = N3.frac (371952151479) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G017082P06LogPositive.hi = N3.frac (46494018935) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743904302958 : Int) * 549755813888 = (371952151479 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogK : Rat) * L2.lo))) = q11EdgeS002G017082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743904302960 : Int) * 68719476736 = (46494018935 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P06LogY * q11EdgeS002G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P06LogY) * q11EdgeS002G017082P06LogP6) / ((1 : Rat) - (q11EdgeS002G017082P06LogY ^ 2))))) + ((q11EdgeS002G017082P06LogUp - q11EdgeS002G017082P06LogDown) / q11EdgeS002G017082P06LogDown)) + ((q11EdgeS002G017082P06LogK : Rat) * L2.hi))) = q11EdgeS002G017082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P06LogValue : QI := ⟨((371952151479 : Rat) / 549755813888), ((46494018935 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082P06LogValue_exact : logI q11EdgeS002G017082P06LogArgument = q11EdgeS002G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P06LogArgument q11EdgeS002G017082P06LogK q11EdgeS002G017082P06LogPositive q11EdgeS002G017082P06LogValue q11EdgeS002G017082P06LogK_exact q11EdgeS002G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06LogArgument = N3.frac (194265481741802427629624919418052735535121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (194265481741802427629624919418052735535121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194265481741802427629624919418052735535120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P06LogPositive.lo = N3.frac (371952151479) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G017082P06LogPositive.hi = N3.frac (46494018935) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G017082P06LogValue.lo = N3.frac (371952151479) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G017082P06LogValue.hi = N3.frac (46494018935) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371952151479 : Int) * 549755813888 = (371952151479 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G017082P06LogPositive.lo = q11EdgeS002G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46494018935 : Int) * 68719476736 = (46494018935 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G017082P06LogPositive.hi = q11EdgeS002G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P06AtanMagnitude : Rat := ((437482406288560032489 : Rat) / 53615538137500000000)
def q11EdgeS002G017082P06AtanReduced : Rat := ((53615538137500000000 : Rat) / 437482406288560032489)
def q11EdgeS002G017082P06AtanRatio : Rat := ((53615538137500000000 : Rat) / 437482406288560032489)
def q11EdgeS002G017082P06AtanDown : Rat := ((4210948455 : Rat) / 34359738368)
def q11EdgeS002G017082P06AtanUp : Rat := ((134750350561 : Rat) / 1099511627776)
def q11EdgeS002G017082P06AtanIndex : Nat := 0
theorem q11EdgeS002G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P06AtanArgument = q11EdgeS002G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P06AtanArgument = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (437482406288560032489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437482406288560032489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P06AtanMagnitude = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (437482406288560032489 : Int) * 53615538137500000000 = (437482406288560032489 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082P06AtanArgument = q11EdgeS002G017082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P06AtanMagnitude = q11EdgeS002G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P06AtanMagnitude = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (437482406288560032489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383866868151060032488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (437482406288560032489 : Int) = (53615538137500000000 : Int) * 1 * (437482406288560032489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P06AtanMagnitude) = N3.frac (53615538137500000000) (437482406288560032489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P06AtanReduced = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hInt14 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 437482406288560032489 = (53615538137500000000 : Int) * 437482406288560032489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P06AtanMagnitude) = q11EdgeS002G017082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P06AtanIndex_exact : atIdx q11EdgeS002G017082P06AtanReduced = q11EdgeS002G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P06AtanReduced = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (437482406288560032489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437482406288560032488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 437482406288560032489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8558101188560032488 rfl
  have hBridge13 : q11EdgeS002G017082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P06AtanIndex]
theorem q11EdgeS002G017082P06AtanRatio_exact : (q11EdgeS002G017082P06AtanReduced - (q11EdgeS002G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P06AtanReduced * ((q11EdgeS002G017082P06AtanIndex : Rat) / 4)) = q11EdgeS002G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P06AtanReduced = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 437482406288560032489) * (437482406288560032489 : Int) = (53615538137500000000 : Int) * 437482406288560032489 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P06AtanReduced - ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (437482406288560032489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 437482406288560032489 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P06AtanReduced * ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P06AtanReduced * ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (437482406288560032489 : Int) = (53615538137500000000 : Int) * 437482406288560032489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P06AtanReduced - ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P06AtanReduced * ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (437482406288560032489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P06AtanRatio = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hInt35 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (437482406288560032489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 437482406288560032489 = (53615538137500000000 : Int) * 437482406288560032489 := rfl
  have hBridge38 : ((q11EdgeS002G017082P06AtanReduced - ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P06AtanReduced * ((q11EdgeS002G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P06AtanDown_exact : rdn q11EdgeS002G017082P06AtanRatio = q11EdgeS002G017082P06AtanDown := by
  have hBridge1 : q11EdgeS002G017082P06AtanRatio = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hInt2 : 0 < (437482406288560032489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134750350560 : Int) * 437482406288560032489 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433019411702260656160 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((134750350560 : Int)+1) * 437482406288560032489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4462994586299376328 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P06AtanRatio) = N3.frac (134750350560) 1099511627776 := root129_rdn_cert (134750350560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134750350560 : Int) * 34359738368 = (4210948455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P06AtanRatio) = q11EdgeS002G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P06AtanUp_exact : rup q11EdgeS002G017082P06AtanRatio = q11EdgeS002G017082P06AtanUp := by
  have hBridge1 : q11EdgeS002G017082P06AtanRatio = N3.frac (53615538137500000000) (437482406288560032489) := rfl
  have hInt2 : 0 < (437482406288560032489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134750350561 : Int)-1) * 437482406288560032489 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433019411702260656159 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (134750350561 : Int) * 437482406288560032489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4462994586299376329 rfl
  have hBridge5 : (rup q11EdgeS002G017082P06AtanRatio) = N3.frac (134750350561) 1099511627776 := root129_rup_cert (134750350561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P06AtanUp = N3.frac (134750350561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134750350561 : Int) * 1099511627776 = (134750350561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P06AtanRatio) = q11EdgeS002G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P06AtanH0 : Rat := ((25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439 : Rat) / (11 * 2 ^ 350))
def q11EdgeS002G017082P06AtanH1 : Rat := ((21178823681528160446493441520785585169585815012109595938384498041569110368719896202051 : Rat) / (33 * 2 ^ 280))
def q11EdgeS002G017082P06AtanH2 : Rat := ((17908602084802657709145118094827523299011263052687544418544460139 : Rat) / (55 * 2 ^ 210))
def q11EdgeS002G017082P06AtanH3 : Rat := ((15154858290497903037498218930690650786275111 : Rat) / (77 * 2 ^ 140))
def q11EdgeS002G017082P06AtanH4 : Rat := ((12826919045875522354439 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P06AtanP1 : Rat := ((17732086890666887025 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G017082P06AtanP2 : Rat := ((314426905498160469446671942804113350625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G017082P06AtanP3 : Rat := ((5575445209056887402979201489569542630779141116411088140625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G017082P06AtanP4 : Rat := ((98864278901149134451092096371797334444789519491423994720189608153364187890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G017082P06AtanP5 : Rat := ((1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G017082P06AtanP6 : Rat := ((31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G017082P06AtanH6_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 6 0 = q11EdgeS002G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P06AtanH5_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 5 1 = q11EdgeS002G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17732086890666887025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH6)) = q11EdgeS002G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 5 0 q11EdgeS002G017082P06AtanH6 q11EdgeS002G017082P06AtanH5 q11EdgeS002G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7dd3c220574598e0 : q11EdgeS002G017082P06AtanH4 = N3.frac (12826919045875522354439) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanH4_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 4 2 = q11EdgeS002G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH4 = N3.frac (12826919045875522354439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7dd3c220574598e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732086890666887025 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-17732086890666887025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH5) = N3.frac (-17732086890666887025) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-17732086890666887025 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12826919045875522354439 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH5)) = N3.frac (12826919045875522354439) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12826919045875522354439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12826919045875522354439 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH5)) = q11EdgeS002G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 4 1 q11EdgeS002G017082P06AtanH5 q11EdgeS002G017082P06AtanH4 q11EdgeS002G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c09e071b6f25eac : q11EdgeS002G017082P06AtanH3 = N3.frac (15154858290497903037498218930690650786275111) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanH3_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 3 3 = q11EdgeS002G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH3 = N3.frac (15154858290497903037498218930690650786275111) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0c09e071b6f25eac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH4 = N3.frac (12826919045875522354439) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7dd3c220574598e0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732086890666887025 : Int) * (12826919045875522354439 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-25272004784557196043941054536442535583775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH4) = N3.frac (-25272004784557196043941054536442535583775) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-25272004784557196043941054536442535583775 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15154858290497903037498218930690650786275111 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH4)) = N3.frac (15154858290497903037498218930690650786275111) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15154858290497903037498218930690650786275111 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15154858290497903037498218930690650786275111 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH4)) = q11EdgeS002G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 3 2 q11EdgeS002G017082P06AtanH4 q11EdgeS002G017082P06AtanH3 q11EdgeS002G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4d48e6d5497daf1 : q11EdgeS002G017082P06AtanH2 = N3.frac (17908602084802657709145118094827523299011263052687544418544460139) (((55 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanH2_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 2 4 = q11EdgeS002G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH2 = N3.frac (17908602084802657709145118094827523299011263052687544418544460139) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f4d48e6d5497daf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH3 = N3.frac (15154858290497903037498218930690650786275111) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0c09e071b6f25eac
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732086890666887025 : Int) * (15154858290497903037498218930690650786275111 : Int) * (((11 * 2 ^ 210 : Nat) : Int) : Int) = (-38389609146121750911908582660666451159766293856366815658047825 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH3) = N3.frac (-38389609146121750911908582660666451159766293856366815658047825) (((11 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 210 : Nat) : Int) + (-38389609146121750911908582660666451159766293856366815658047825 : Int) * 5) * (((55 * 2 ^ 210 : Nat) : Int) : Int) = (17908602084802657709145118094827523299011263052687544418544460139 : Int) * 5 * ((11 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH3)) = N3.frac (17908602084802657709145118094827523299011263052687544418544460139) (((55 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (17908602084802657709145118094827523299011263052687544418544460139 : Int) * ((55 * 2 ^ 210 : Nat) : Int) = (17908602084802657709145118094827523299011263052687544418544460139 : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH3)) = q11EdgeS002G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 2 3 q11EdgeS002G017082P06AtanH3 q11EdgeS002G017082P06AtanH2 q11EdgeS002G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_447a4e8059243281 : q11EdgeS002G017082P06AtanH1 = N3.frac (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051) (((33 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanH1_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 1 5 = q11EdgeS002G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH1 = N3.frac (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051) (((33 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_447a4e8059243281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH2 = N3.frac (17908602084802657709145118094827523299011263052687544418544460139) (((55 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f4d48e6d5497daf1
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732086890666887025 : Int) * (17908602084802657709145118094827523299011263052687544418544460139 : Int) * (((11 * 2 ^ 280 : Nat) : Int) : Int) = (-63511377651619777873546484757707601160220072487979598461812821852945589512465759295 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((55 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH2) = N3.frac (-63511377651619777873546484757707601160220072487979598461812821852945589512465759295) (((11 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 280 : Nat) : Int) + (-63511377651619777873546484757707601160220072487979598461812821852945589512465759295 : Int) * 3) * (((33 * 2 ^ 280 : Nat) : Int) : Int) = (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051 : Int) * 3 * ((11 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH2)) = N3.frac (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051) (((33 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051 : Int) * ((33 * 2 ^ 280 : Nat) : Int) = (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051 : Int) * ((33 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH2)) = q11EdgeS002G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 1 4 q11EdgeS002G017082P06AtanH2 q11EdgeS002G017082P06AtanH1 q11EdgeS002G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d0905e1fb702d77c : q11EdgeS002G017082P06AtanH0 = N3.frac (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439) (((11 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanH0_exact : hsum (-q11EdgeS002G017082P06AtanDown ^ 2) 0 6 = q11EdgeS002G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge8 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (-17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P06AtanH0 = N3.frac (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439) (((11 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d0905e1fb702d77c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P06AtanH1 = N3.frac (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051) (((33 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_447a4e8059243281
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732086890666887025 : Int) * (21178823681528160446493441520785585169585815012109595938384498041569110368719896202051 : Int) * (((11 * 2 ^ 350 : Nat) : Int) : Int) = (-125181580587656970579018921078529473394799743887607654012617037637146539401067162624080530949294863429425 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((33 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH1) = N3.frac (-125181580587656970579018921078529473394799743887607654012617037637146539401067162624080530949294863429425) (((11 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 350 : Nat) : Int) + (-125181580587656970579018921078529473394799743887607654012617037637146539401067162624080530949294863429425 : Int) * 1) * (((11 * 2 ^ 350 : Nat) : Int) : Int) = (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439 : Int) * 1 * ((11 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH1)) = N3.frac (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439) (((11 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439 : Int) * ((11 * 2 ^ 350 : Nat) : Int) = (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439 : Int) * ((11 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P06AtanDown ^ 2)) * q11EdgeS002G017082P06AtanH1)) = q11EdgeS002G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P06AtanDown ^ 2) 0 5 q11EdgeS002G017082P06AtanH1 q11EdgeS002G017082P06AtanH0 q11EdgeS002G017082P06AtanH1_exact hBridge33
theorem q11EdgeS002G017082P06AtanP0_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_476a5267fe5de63c : q11EdgeS002G017082P06AtanP1 = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP1_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP1 = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_476a5267fe5de63c
  have hBridge2 : q11EdgeS002G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP0 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17732086890666887025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (17732086890666887025 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP0 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 0 q11EdgeS002G017082P06AtanP0 q11EdgeS002G017082P06AtanP1 q11EdgeS002G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_719ddffe30033f89 : q11EdgeS002G017082P06AtanP2 = N3.frac (314426905498160469446671942804113350625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP2_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP2 = N3.frac (314426905498160469446671942804113350625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_719ddffe30033f89
  have hBridge2 : q11EdgeS002G017082P06AtanP1 = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_476a5267fe5de63c
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17732086890666887025 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (314426905498160469446671942804113350625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP1 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (314426905498160469446671942804113350625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314426905498160469446671942804113350625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (314426905498160469446671942804113350625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP1 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 1 q11EdgeS002G017082P06AtanP1 q11EdgeS002G017082P06AtanP2 q11EdgeS002G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9bf1f61da3250304 : q11EdgeS002G017082P06AtanP3 = N3.frac (5575445209056887402979201489569542630779141116411088140625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP3_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP3 = N3.frac (5575445209056887402979201489569542630779141116411088140625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9bf1f61da3250304
  have hBridge2 : q11EdgeS002G017082P06AtanP2 = N3.frac (314426905498160469446671942804113350625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_719ddffe30033f89
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314426905498160469446671942804113350625 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (5575445209056887402979201489569542630779141116411088140625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP2 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (5575445209056887402979201489569542630779141116411088140625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5575445209056887402979201489569542630779141116411088140625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (5575445209056887402979201489569542630779141116411088140625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP2 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 2 q11EdgeS002G017082P06AtanP2 q11EdgeS002G017082P06AtanP3 q11EdgeS002G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f76bcccc4516de67 : q11EdgeS002G017082P06AtanP4 = N3.frac (98864278901149134451092096371797334444789519491423994720189608153364187890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP4_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP4 = N3.frac (98864278901149134451092096371797334444789519491423994720189608153364187890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f76bcccc4516de67
  have hBridge2 : q11EdgeS002G017082P06AtanP3 = N3.frac (5575445209056887402979201489569542630779141116411088140625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9bf1f61da3250304
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5575445209056887402979201489569542630779141116411088140625 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (98864278901149134451092096371797334444789519491423994720189608153364187890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP3 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (98864278901149134451092096371797334444789519491423994720189608153364187890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98864278901149134451092096371797334444789519491423994720189608153364187890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (98864278901149134451092096371797334444789519491423994720189608153364187890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP3 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 3 q11EdgeS002G017082P06AtanP3 q11EdgeS002G017082P06AtanP4 q11EdgeS002G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d70806d2742f98b9 : q11EdgeS002G017082P06AtanP5 = N3.frac (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP5_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP5 = N3.frac (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d70806d2742f98b9
  have hBridge2 : q11EdgeS002G017082P06AtanP4 = N3.frac (98864278901149134451092096371797334444789519491423994720189608153364187890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f76bcccc4516de67
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98864278901149134451092096371797334444789519491423994720189608153364187890625 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP4 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP4 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 4 q11EdgeS002G017082P06AtanP4 q11EdgeS002G017082P06AtanP5 q11EdgeS002G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac4216eee23bb699 : q11EdgeS002G017082P06AtanP6 = N3.frac (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanP6_exact : (q11EdgeS002G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P06AtanP6 = N3.frac (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_ac4216eee23bb699
  have hBridge2 : q11EdgeS002G017082P06AtanP5 = N3.frac (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d70806d2742f98b9
  have hBridge3 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4210948455 : Int) * (4210948455 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (17732086890666887025 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P06AtanDown ^ 2) = (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanDown) := pow_two q11EdgeS002G017082P06AtanDown
  have hBridge10 : (q11EdgeS002G017082P06AtanDown ^ 2) = N3.frac (17732086890666887025) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1753069983858301477770215123612377895995798885654094593614118629903069180708161103410169931640625 : Int) * (17732086890666887025 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P06AtanP5 * (q11EdgeS002G017082P06AtanDown ^ 2)) = N3.frac (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P06AtanP5 * (q11EdgeS002G017082P06AtanDown ^ 2)) = q11EdgeS002G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P06AtanDown ^ 2) 5 q11EdgeS002G017082P06AtanP5 q11EdgeS002G017082P06AtanP6 q11EdgeS002G017082P06AtanP5_exact hBridge19
def q11EdgeS002G017082P06AtanSeries : QI := ⟨((1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Rat) / (143 * 2 ^ 455)), ((1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Rat) / (143 * 2 ^ 455))⟩
def q11EdgeS002G017082P06AtanShifted : QI := ⟨((1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Rat) / (143 * 2 ^ 455)), ((1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Rat) / (143 * 2 ^ 455))⟩
def q11EdgeS002G017082P06AtanPositive : QI := ⟨((1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Rat) / (13637542724609375 * 2 ^ 455)), ((1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Rat) / (13637542724609375 * 2 ^ 455))⟩
def q11EdgeS002G017082P06AtanValue : QI := ⟨((1593027095315 : Rat) / 1099511627776), ((1593027095317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_58f1ede0b3fc9649 : q11EdgeS002G017082P06AtanSeries.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c8f4c392988f4d0 : q11EdgeS002G017082P06AtanSeries.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanSeries_exact : atser q11EdgeS002G017082P06AtanRatio = q11EdgeS002G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P06AtanRatio q11EdgeS002G017082P06AtanDown q11EdgeS002G017082P06AtanUp q11EdgeS002G017082P06AtanH0 q11EdgeS002G017082P06AtanP6 q11EdgeS002G017082P06AtanSeries
    q11EdgeS002G017082P06AtanDown_exact q11EdgeS002G017082P06AtanUp_exact q11EdgeS002G017082P06AtanH0_exact q11EdgeS002G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06AtanDown = N3.frac (4210948455) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G017082P06AtanUp = N3.frac (134750350561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P06AtanH0 = N3.frac (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439) (((11 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d0905e1fb702d77c
  have hBridge7 : q11EdgeS002G017082P06AtanP6 = N3.frac (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_ac4216eee23bb699
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (4210948455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4210948455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (4210948455 : Int) * (25103303195303129657140010927244426875367415136963484707100860195619005097572265726146123553262087688671439 : Int) * (((11 * 2 ^ 385 : Nat) : Int) : Int) = (105708715805658277086398408732763036758188894328339999318782494769912847284259056610364472080848098362685517059676745 : Int) * 34359738368 * ((11 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) = N3.frac (105708715805658277086398408732763036758188894328339999318782494769912847284259056610364472080848098362685517059676745) (((11 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4210948455 : Int) * (31085589279195398877788918719950057928708754863619977549596964998812878561091358262079061488990848334362519775390625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) = N3.frac (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat)) = N3.frac (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((105708715805658277086398408732763036758188894328339999318782494769912847284259056610364472080848098362685517059676745 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375 : Int) * ((11 * 2 ^ 385 : Nat) : Int)) * (((143 * 2 ^ 455 : Nat) : Int) : Int) = (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * ((11 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) - ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat))) = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((105708715805658277086398408732763036758188894328339999318782494769912847284259056610364472080848098362685517059676745 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (130899814147992428547533981099894274112056631437934280169610025634440167810930278187553309064916012302723176058088099365234375 : Int) * ((11 * 2 ^ 385 : Nat) : Int)) * (((143 * 2 ^ 455 : Nat) : Int) : Int) = (1622384713521898293271936054925610123263709358106650471545146861282353155075036147446928474288851372760600816702045922687309730186189351565 : Int) * ((11 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) + ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat))) = N3.frac (1622384713521898293271936054925610123263709358106650471545146861282353155075036147446928474288851372760600816702045922687309730186189351565) (((143 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134750350561 : Int) * 34359738368 - (4210948455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G017082P06AtanUp - q11EdgeS002G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((1622384713521898293271936054925610123263709358106650471545146861282353155075036147446928474288851372760600816702045922687309730186189351565 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 455 : Nat) : Int)) * (((143 * 2 ^ 455 : Nat) : Int) : Int) = (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * ((143 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) + ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P06AtanUp - q11EdgeS002G017082P06AtanDown)) = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P06AtanSeries.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_58f1ede0b3fc9649
  have hBridge52 : q11EdgeS002G017082P06AtanSeries.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9c8f4c392988f4d0
  have hInt53 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * ((143 * 2 ^ 455 : Nat) : Int) = (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) - ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat))) = q11EdgeS002G017082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * ((143 * 2 ^ 455 : Nat) : Int) = (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanH0) + ((q11EdgeS002G017082P06AtanDown * q11EdgeS002G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P06AtanUp - q11EdgeS002G017082P06AtanDown)) = q11EdgeS002G017082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ea320ea9421e628 : q11EdgeS002G017082P06AtanShifted.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e342c89c162be95f : q11EdgeS002G017082P06AtanShifted.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanShifted_exact : atanS q11EdgeS002G017082P06AtanReduced = q11EdgeS002G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P06AtanReduced q11EdgeS002G017082P06AtanRatio q11EdgeS002G017082P06AtanIndex q11EdgeS002G017082P06AtanSeries q11EdgeS002G017082P06AtanShifted
    q11EdgeS002G017082P06AtanIndex_exact q11EdgeS002G017082P06AtanRatio_exact q11EdgeS002G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06AtanSeries.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_58f1ede0b3fc9649
  have hBridge5 : q11EdgeS002G017082P06AtanSeries.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9c8f4c392988f4d0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 455 : Nat) : Int) + (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * 1) * (((143 * 2 ^ 455 : Nat) : Int) : Int) = (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * 1 * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P06AtanSeries.lo) = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 455 : Nat) : Int) + (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * 1) * (((143 * 2 ^ 455 : Nat) : Int) : Int) = (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * 1 * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P06AtanSeries.hi) = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P06AtanShifted.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ea320ea9421e628
  have hBridge17 : q11EdgeS002G017082P06AtanShifted.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e342c89c162be95f
  have hInt18 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * ((143 * 2 ^ 455 : Nat) : Int) = (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P06AtanSeries.lo) = q11EdgeS002G017082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * ((143 * 2 ^ 455 : Nat) : Int) = (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P06AtanSeries.hi) = q11EdgeS002G017082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1168c7fed615f327 : q11EdgeS002G017082P06AtanPositive.lo = N3.frac (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65ccdf8843a68e46 : q11EdgeS002G017082P06AtanPositive.hi = N3.frac (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P06AtanPositive_exact : atanP q11EdgeS002G017082P06AtanMagnitude = q11EdgeS002G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P06AtanMagnitude q11EdgeS002G017082P06AtanReduced q11EdgeS002G017082P06AtanShifted q11EdgeS002G017082P06AtanPositive
    q11EdgeS002G017082P06AtanReduced_exact q11EdgeS002G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06AtanMagnitude = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (437482406288560032489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383866868151060032488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P06AtanShifted.lo = N3.frac (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ea320ea9421e628
  have hBridge24 : q11EdgeS002G017082P06AtanShifted.hi = N3.frac (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389) (((143 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e342c89c162be95f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 455 : Nat) : Int) - (1622384713533998261724672765280825981061941199219669590862125064720139366623738871049717917162835636068489365275896232232215757736590453389 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) = (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Int) * 100000000000000000000 * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P06AtanShifted.hi) = N3.frac (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 455 : Nat) : Int) - (1622384713519018497360680221497564375679511684076185225653512307118621734511078463755088008168725199961172664431386012814031792000154195315 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) = (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Int) * 200000000000000000000 * ((143 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P06AtanShifted.lo) = N3.frac (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P06AtanPositive.lo = N3.frac (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1168c7fed615f327
  have hBridge46 : q11EdgeS002G017082P06AtanPositive.hi = N3.frac (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65ccdf8843a68e46
  have hInt47 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) = (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P06AtanShifted.hi) = q11EdgeS002G017082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) = (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P06AtanShifted.lo) = q11EdgeS002G017082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P06AtanValue_exact : atanI q11EdgeS002G017082P06AtanArgument = q11EdgeS002G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P06AtanArgument q11EdgeS002G017082P06AtanMagnitude q11EdgeS002G017082P06AtanPositive q11EdgeS002G017082P06AtanValue
    q11EdgeS002G017082P06AtanMagnitude_exact q11EdgeS002G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06AtanArgument = N3.frac (437482406288560032489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (437482406288560032489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437482406288560032489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P06AtanPositive.lo = N3.frac (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1168c7fed615f327
  have hBridge10 : q11EdgeS002G017082P06AtanPositive.hi = N3.frac (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389) (((13637542724609375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65ccdf8843a68e46
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1593027095315 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) ≤ (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 685643835875038697307907369349334063893917982805087788028576424249536984054192588096140937324096084337826303846266288814108454362155362089432623981002752 rfl
  have hInt13 : (1838262328879626786117817180074490550226575231986767881449356303955920616399605096319163909208049467777977611019958430454819525045683893649286629954157827 : Int) * 1099511627776 < ((1593027095315 : Int)+1) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 583129816154646182435174961314541038798595622886885876769435031839713726397661697006951350909158186599539914289671985654830120258107037910567376018997247 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P06AtanPositive.lo) = N3.frac (1593027095315) 1099511627776 := root129_rdn_cert (1593027095315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1593027095317 : Int)-1) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) < (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 987612330594295293684852293227356398629936514818771189724505144377715029202663427259296921713722452906264742434733319174501377394171932747842386462244863 rfl
  have hInt17 : (1838262328881055367778136777684086378092700684986015865400224721212430490837854912290885750699963131074689504655310933367179234948813637099306188549915389 : Int) * 1099511627776 ≤ (1593027095317 : Int) * ((13637542724609375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281161321435389586058230037436518704062577090873202475073506311711535681249190857843795366519531818031101475701204955294437197226090467252157613537755136 rfl
  have hBridge18 : (rup q11EdgeS002G017082P06AtanPositive.hi) = N3.frac (1593027095317) 1099511627776 := root129_rup_cert (1593027095317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P06AtanValue.lo = N3.frac (1593027095315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P06AtanValue.hi = N3.frac (1593027095317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593027095315 : Int) * 1099511627776 = (1593027095315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P06AtanPositive.lo) = q11EdgeS002G017082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593027095317 : Int) * 1099511627776 = (1593027095317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P06AtanPositive.hi) = q11EdgeS002G017082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P06 : EV := ⟨⟨((-741067331995 : Rat) / 1099511627776), ((-92633416499 : Rat) / 137438953472)⟩, ⟨((371952151479 : Rat) / 1099511627776), ((46494018935 : Rat) / 137438953472)⟩, ⟨((1593027095315 : Rat) / 1099511627776), ((1593027095317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P06AtU_exact : edge q11EdgeS002G017082P06U q11EdgeS002G017082Y = q11EdgeS002G017082P06 := by
  refine q11Edge082_exact q11EdgeS002G017082P06U q11EdgeS002G017082Y q11EdgeS002G017082P06LogArgument q11EdgeS002G017082P06AtanArgument q11EdgeS002G017082P06LogValue q11EdgeS002G017082P06AtanValue q11EdgeS002G017082P06
    q11EdgeS002G017082P06LogArgument_exact q11EdgeS002G017082P06AtanArgument_exact q11EdgeS002G017082P06LogValue_exact q11EdgeS002G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P06U = N3.frac (437482406288560032489) (314254124249208805000) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (314254124249208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314254124249208804999 rfl
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (437482406288560032489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437482406288560032489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P06LogValue.lo = N3.frac (371952151479) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G017082P06LogValue.hi = N3.frac (46494018935) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371952151479 : Int) * (1099511627776 : Int) = (371952151479 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) = N3.frac (371952151479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46494018935 : Int) * (137438953472 : Int) = (46494018935 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) = N3.frac (46494018935) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P06AtanValue.lo = N3.frac (1593027095315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P06AtanValue.hi = N3.frac (1593027095317) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371952151479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727559476297 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727559476297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (437482406288560032489 : Int) * (-727559476297 : Int) * (345526063688568927065661767680000 : Int) = (-318294470408456116699942145413233 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (-318294470408456116699942145413233) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1593027095315 : Int) * (2159537898053555794160386048 : Int) = (533818781143326437973828125 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.lo) = N3.frac (533818781143326437973828125) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-318294470408456116699942145413233 : Int) * 2159537898053555794160386048 + (533818781143326437973828125 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-232883465425523886624129645413233 : Int) * 345526063688568927065661767680000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.lo)) = N3.frac (-232883465425523886624129645413233) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46494018935 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90944934537 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90944934537) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (437482406288560032489 : Int) * (-90944934537 : Int) * (43190757961071115883207720960000 : Int) = (-39786808801002329286706698172593 : Int) * 314254124249208805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (-39786808801002329286706698172593) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1593027095317 : Int) * (2159537898053555794160386048 : Int) = (533818781143996632200546875 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.hi) = N3.frac (533818781143996632200546875) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-39786808801002329286706698172593 : Int) * 2159537898053555794160386048 + (533818781143996632200546875 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (-29110433178122396642695760672593 : Int) * 43190757961071115883207720960000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.hi)) = N3.frac (-29110433178122396642695760672593) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-741067331995 : Int) * 345526063688568927065661767680000 ≤ (-232883465425523886624129645413233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288638280542850446131612920840192 rfl
  have hInt80 : (-232883465425523886624129645413233 : Int) * 1099511627776 < ((-741067331995 : Int)+1) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56887783145718480934048846839807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.lo))) = N3.frac (-741067331995) 1099511627776 := root129_rdn_cert (-741067331995 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-741067331992 : Int)-1) * 43190757961071115883207720960000 < (-29110433178122396642695760672593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24563120131338284587970652536831 rfl
  have hInt84 : (-29110433178122396642695760672593 : Int) * 1099511627776 ≤ (-741067331992 : Int) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18627637829732831295237068423168 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.hi))) = N3.frac (-741067331992) 1099511627776 := root129_rup_cert (-741067331992 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P06.g.lo = N3.frac (-741067331995) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-741067331995 : Int) * 1099511627776 = (-741067331995 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.lo))) = q11EdgeS002G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P06.g.hi = N3.frac (-92633416499) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-741067331992 : Int) * 137438953472 = (-92633416499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P06AtanValue.hi))) = q11EdgeS002G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P06.l.lo = N3.frac (371952151479) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371952151479 : Int) * 1099511627776 = (371952151479 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.lo) = q11EdgeS002G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P06.l.hi = N3.frac (46494018935) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46494018935 : Int) * 137438953472 = (46494018935 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P06LogValue.hi) = q11EdgeS002G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P06.a.lo = N3.frac (1593027095315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1593027095315 : Int) * 1099511627776 = (1593027095315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P06AtanValue.lo = q11EdgeS002G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P06.a.hi = N3.frac (1593027095317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1593027095317 : Int) * 1099511627776 = (1593027095317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P06AtanValue.hi = q11EdgeS002G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P06_exact : edge (q11EdgeS002G017082X - pinnedEdge 6) q11EdgeS002G017082Y = q11EdgeS002G017082P06 := by
  rw [q11EdgeS002G017082P06U_exact]
  exact q11EdgeS002G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
