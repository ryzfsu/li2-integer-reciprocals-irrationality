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
def q11EdgeS002G017082P08U : Rat := ((358918875226257831239 : Rat) / 314254124249208805000)
def q11EdgeS002G017082P08LogArgument : Rat := ((131697384923455754516582328446975804275121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082P08AtanArgument : Rat := ((358918875226257831239 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082P08U_exact : q11EdgeS002G017082X - pinnedEdge 8 = q11EdgeS002G017082P08U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (40 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (358918875226257831239 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 8) = N3.frac (358918875226257831239) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P08U = N3.frac (358918875226257831239) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (358918875226257831239 : Int) * 314254124249208805000 = (358918875226257831239 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 8) = q11EdgeS002G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P08LogArgument_exact : q11EdgeS002G017082P08U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P08LogArgument := by
  have hBridge1 : q11EdgeS002G017082P08U = N3.frac (358918875226257831239) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358918875226257831239 : Int) * (358918875226257831239 : Int) * (98755654607637165478828668489528025000000 : Int) = (128822758993682037547676078446975804275121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082P08U * q11EdgeS002G017082P08U) = N3.frac (128822758993682037547676078446975804275121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08U ^ 2) = (q11EdgeS002G017082P08U * q11EdgeS002G017082P08U) := pow_two q11EdgeS002G017082P08U
  have hBridge8 : (q11EdgeS002G017082P08U ^ 2) = N3.frac (128822758993682037547676078446975804275121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((128822758993682037547676078446975804275121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P08U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P08LogArgument = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 = (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P08U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P08AtanArgument_exact : q11EdgeS002G017082P08U / q11EdgeS002G017082Y = q11EdgeS002G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P08U = N3.frac (358918875226257831239) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358918875226257831239 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (358918875226257831239 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P08U / q11EdgeS002G017082Y) = N3.frac (358918875226257831239) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P08AtanArgument = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (358918875226257831239 : Int) * 53615538137500000000 = (358918875226257831239 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P08U / q11EdgeS002G017082Y) = q11EdgeS002G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P08LogK : Int := 1
def q11EdgeS002G017082P08LogDown : Rat := ((183284196037 : Rat) / 274877906944)
def q11EdgeS002G017082P08LogUp : Rat := ((733136784149 : Rat) / 1099511627776)
def q11EdgeS002G017082P08LogY : Rat := ((-91593710907 : Rat) / 458162102981)
theorem q11EdgeS002G017082P08LogK_exact : logRed q11EdgeS002G017082P08LogArgument = q11EdgeS002G017082P08LogK := by
  have hBridge1 : q11EdgeS002G017082P08LogArgument = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (49171754954188621411424133443728993171281 : Int) * 131697384923455754516582328446975804275121 + (-65573880961980102905216727908279692770848 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P08LogArgument.num = (131697384923455754516582328446975804275121 : Int) ∧ q11EdgeS002G017082P08LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (49171754954188621411424133443728993171281) (-65573880961980102905216727908279692770848) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131697384923455754516582328446975804275121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131697384923455754516582328446975804275121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131697384923455754516582328446975804275121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131697384923455754516582328446975804275121 : Int) * 1 * (98755654607637165478828668489528025000000 : Int) = (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P08LogArgument / pow2z (0 : Int)) = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt41 : (4 : Int) * 98755654607637165478828668489528025000000 < (131697384923455754516582328446975804275121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69536339818601634432311382815312825362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131697384923455754516582328446975804275121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G017082P08LogDown_exact : rdn (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK) = q11EdgeS002G017082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogArgument = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197511309215274330957657336979056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131697384923455754516582328446975804275121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK) = N3.frac (131697384923455754516582328446975804275121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197511309215274330957657336979056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733136784148 : Int) * 197511309215274330957657336979056050000000 ≤ (131697384923455754516582328446975804275121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83817371732558746487922937381575049360896 rfl
  have hInt18 : (131697384923455754516582328446975804275121 : Int) * 1099511627776 < ((733136784148 : Int)+1) * 197511309215274330957657336979056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113693937482715584469734399597481000639103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK)) = N3.frac (733136784148) 1099511627776 := root129_rdn_cert (733136784148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P08LogDown = N3.frac (183284196037) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733136784148 : Int) * 274877906944 = (183284196037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK)) = q11EdgeS002G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P08LogUp_exact : rup (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK) = q11EdgeS002G017082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogArgument = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197511309215274330957657336979056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131697384923455754516582328446975804275121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (131697384923455754516582328446975804275121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK) = N3.frac (131697384923455754516582328446975804275121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197511309215274330957657336979056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733136784149 : Int)-1) * 197511309215274330957657336979056050000000 < (131697384923455754516582328446975804275121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83817371732558746487922937381575049360895 rfl
  have hInt18 : (131697384923455754516582328446975804275121 : Int) * 1099511627776 ≤ (733136784149 : Int) * 197511309215274330957657336979056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113693937482715584469734399597481000639104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK)) = N3.frac (733136784149) 1099511627776 := root129_rup_cert (733136784149 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P08LogUp = N3.frac (733136784149) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733136784149 : Int) * 1099511627776 = (733136784149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P08LogArgument / pow2z q11EdgeS002G017082P08LogK)) = q11EdgeS002G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P08LogY_exact : logCoordinate q11EdgeS002G017082P08LogDown = q11EdgeS002G017082P08LogY := by
  have hBridge1 : q11EdgeS002G017082P08LogDown = N3.frac (183284196037) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183284196037 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91593710907 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P08LogDown - (1 : Rat)) = N3.frac (-91593710907) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183284196037 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458162102981 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P08LogDown + (1 : Rat)) = N3.frac (458162102981) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91593710907 : Int) * 274877906944 * (458162102981 : Int) = (-91593710907 : Int) * 274877906944 * (458162102981 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P08LogDown - (1 : Rat)) / (q11EdgeS002G017082P08LogDown + (1 : Rat))) = N3.frac (-91593710907) (458162102981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P08LogDown = ((q11EdgeS002G017082P08LogDown - (1 : Rat)) / (q11EdgeS002G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P08LogDown = N3.frac (-91593710907) (458162102981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt23 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91593710907 : Int) * 458162102981 = (-91593710907 : Int) * 458162102981 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P08LogDown = q11EdgeS002G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P08LogH0 : Rat := ((159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252 : Rat) / 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385)
def q11EdgeS002G017082P08LogH1 : Rat := ((765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249 : Rat) / 2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355)
def q11EdgeS002G017082P08LogH2 : Rat := ((733190355428955323136837869949421772769142494300055438798584609005033312 : Rat) / 3561030642173887139821553663710457838433249260820239972748916741072594185)
def q11EdgeS002G017082P08LogH3 : Rat := ((500255257583043738432506391547282252748958262855 : Rat) / 3392871247103198814696110348421350012459989118717)
def q11EdgeS002G017082P08LogH4 : Rat := ((2384542309587132756813812 : Rat) / 20781338748189272459549739)
def q11EdgeS002G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P08LogP1 : Rat := ((8389407877715090762649 : Rat) / 209912512607972449086361)
def q11EdgeS002G017082P08LogP2 : Rat := ((70382164538668023283386270771171928453497201 : Rat) / 44063262949392192398650783745731818343636222321)
def q11EdgeS002G017082P08LogP3 : Rat := ((590464685631341221338503703261670618506063197948163653594276845449 : Rat) / 9249430239412693869666373152494695684242205872260363565581601924863881)
def q11EdgeS002G017082P08LogP4 : Rat := ((4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401 : Rat) / 1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041)
def q11EdgeS002G017082P08LogP5 : Rat := ((41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249 : Rat) / 407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801)
def q11EdgeS002G017082P08LogP6 : Rat := ((348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601 : Rat) / 85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161)
theorem q11EdgeS002G017082P08LogH6_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 6 0 = q11EdgeS002G017082P08LogH6 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P08LogH5_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 5 1 = q11EdgeS002G017082P08LogH5 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 209912512607972449086361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH6)) = q11EdgeS002G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 5 0 q11EdgeS002G017082P08LogH6 q11EdgeS002G017082P08LogH5 q11EdgeS002G017082P08LogH6_exact hBridge32
theorem q11EdgeS002G017082P08LogH4_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 4 2 = q11EdgeS002G017082P08LogH4 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH4 = N3.frac (2384542309587132756813812) (20781338748189272459549739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2309037638687696939949971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (1 : Int) * (2309037638687696939949971 : Int) = (8389407877715090762649 : Int) * 209912512607972449086361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH5) = N3.frac (8389407877715090762649) (2309037638687696939949971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2309037638687696939949971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20781338748189272459549739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2309037638687696939949971 + (8389407877715090762649 : Int) * 9) * (20781338748189272459549739 : Int) = (2384542309587132756813812 : Int) * 9 * 2309037638687696939949971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH5)) = N3.frac (2384542309587132756813812) (20781338748189272459549739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20781338748189272459549739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20781338748189272459549739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2384542309587132756813812 : Int) * 20781338748189272459549739 = (2384542309587132756813812 : Int) * 20781338748189272459549739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH5)) = q11EdgeS002G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 4 1 q11EdgeS002G017082P08LogH5 q11EdgeS002G017082P08LogH4 q11EdgeS002G017082P08LogH5_exact hBridge32
theorem q11EdgeS002G017082P08LogH3_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 3 3 = q11EdgeS002G017082P08LogH3 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH3 = N3.frac (500255257583043738432506391547282252748958262855) (3392871247103198814696110348421350012459989118717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH4 = N3.frac (2384542309587132756813812) (20781338748189272459549739) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20781338748189272459549739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (484695892443314116385158621203050001779998445531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (2384542309587132756813812 : Int) * (484695892443314116385158621203050001779998445531 : Int) = (2222766448532803149621110049176035852708545332 : Int) * 209912512607972449086361 * 20781338748189272459549739 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH4) = N3.frac (2222766448532803149621110049176035852708545332) (484695892443314116385158621203050001779998445531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484695892443314116385158621203050001779998445531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3392871247103198814696110348421350012459989118717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 484695892443314116385158621203050001779998445531 + (2222766448532803149621110049176035852708545332 : Int) * 7) * (3392871247103198814696110348421350012459989118717 : Int) = (500255257583043738432506391547282252748958262855 : Int) * 7 * 484695892443314116385158621203050001779998445531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH4)) = N3.frac (500255257583043738432506391547282252748958262855) (3392871247103198814696110348421350012459989118717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3392871247103198814696110348421350012459989118717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3392871247103198814696110348421350012459989118717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (500255257583043738432506391547282252748958262855 : Int) * 3392871247103198814696110348421350012459989118717 = (500255257583043738432506391547282252748958262855 : Int) * 3392871247103198814696110348421350012459989118717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH4)) = q11EdgeS002G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 3 2 q11EdgeS002G017082P08LogH4 q11EdgeS002G017082P08LogH3 q11EdgeS002G017082P08LogH4_exact hBridge32
theorem q11EdgeS002G017082P08LogH2_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 2 4 = q11EdgeS002G017082P08LogH2 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH2 = N3.frac (733190355428955323136837869949421772769142494300055438798584609005033312) (3561030642173887139821553663710457838433249260820239972748916741072594185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH3 = N3.frac (500255257583043738432506391547282252748958262855) (3392871247103198814696110348421350012459989118717) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3392871247103198814696110348421350012459989118717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (712206128434777427964310732742091567686649852164047994549783348214518837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (500255257583043738432506391547282252748958262855 : Int) * (712206128434777427964310732742091567686649852164047994549783348214518837 : Int) = (4196845398835579034505427441466041016498528427201488849760252158102895 : Int) * 209912512607972449086361 * 3392871247103198814696110348421350012459989118717 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH3) = N3.frac (4196845398835579034505427441466041016498528427201488849760252158102895) (712206128434777427964310732742091567686649852164047994549783348214518837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (712206128434777427964310732742091567686649852164047994549783348214518837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3561030642173887139821553663710457838433249260820239972748916741072594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 712206128434777427964310732742091567686649852164047994549783348214518837 + (4196845398835579034505427441466041016498528427201488849760252158102895 : Int) * 5) * (3561030642173887139821553663710457838433249260820239972748916741072594185 : Int) = (733190355428955323136837869949421772769142494300055438798584609005033312 : Int) * 5 * 712206128434777427964310732742091567686649852164047994549783348214518837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH3)) = N3.frac (733190355428955323136837869949421772769142494300055438798584609005033312) (3561030642173887139821553663710457838433249260820239972748916741072594185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3561030642173887139821553663710457838433249260820239972748916741072594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3561030642173887139821553663710457838433249260820239972748916741072594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733190355428955323136837869949421772769142494300055438798584609005033312 : Int) * 3561030642173887139821553663710457838433249260820239972748916741072594185 = (733190355428955323136837869949421772769142494300055438798584609005033312 : Int) * 3561030642173887139821553663710457838433249260820239972748916741072594185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH3)) = q11EdgeS002G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 2 3 q11EdgeS002G017082P08LogH3 q11EdgeS002G017082P08LogH2 q11EdgeS002G017082P08LogH3_exact hBridge32
theorem q11EdgeS002G017082P08LogH1_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 1 5 = q11EdgeS002G017082P08LogH1 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH1 = N3.frac (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249) (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH2 = N3.frac (733190355428955323136837869949421772769142494300055438798584609005033312) (3561030642173887139821553663710457838433249260820239972748916741072594185) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3561030642173887139821553663710457838433249260820239972748916741072594185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (733190355428955323136837869949421772769142494300055438798584609005033312 : Int) * (747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785 : Int) = (6151032943700405152235851014584850239473144838762364386656317914411251812695361368157730363488 : Int) * 209912512607972449086361 * 3561030642173887139821553663710457838433249260820239972748916741072594185 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH2) = N3.frac (6151032943700405152235851014584850239473144838762364386656317914411251812695361368157730363488) (747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785 + (6151032943700405152235851014584850239473144838762364386656317914411251812695361368157730363488 : Int) * 3) * (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 : Int) = (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249 : Int) * 3 * 747504889572702311118472576827959916728712171556127478635791542810950737183515892113379371410785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH2)) = N3.frac (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249) (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249 : Int) * 2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 = (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249 : Int) * 2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH2)) = q11EdgeS002G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 1 4 q11EdgeS002G017082P08LogH2 q11EdgeS002G017082P08LogH1 q11EdgeS002G017082P08LogH2_exact hBridge32
theorem q11EdgeS002G017082P08LogH0_exact : hsum (q11EdgeS002G017082P08LogY ^ 2) 0 6 = q11EdgeS002G017082P08LogH0 := by
  have hBridge1 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt2 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge6 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge8 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P08LogH0 = N3.frac (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252) (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P08LogH1 = N3.frac (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249) (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355) := rfl
  have hInt19 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8389407877715090762649 : Int) * (765957988403803526575180129871714467447131606072414571795760496554184492621601976217852562501249 : Int) * (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) = (2141977993971224481564988258743548550266780380699837355102243440221145959552264908340616475472787644142143362141682867 : Int) * 209912512607972449086361 * 2242514668718106933355417730483879750186136514668382435907374628432852211550547676340138114232355 := rfl
  have hBridge23 : ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH1) = N3.frac (2141977993971224481564988258743548550266780380699837355102243440221145959552264908340616475472787644142143362141682867) (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 + (2141977993971224481564988258743548550266780380699837355102243440221145959552264908340616475472787644142143362141682867 : Int) * 1) * (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) = (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252 : Int) * 1 * 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH1)) = N3.frac (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252) (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252 : Int) * 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 = (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252 : Int) * 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P08LogY ^ 2) * q11EdgeS002G017082P08LogH1)) = q11EdgeS002G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 0 5 q11EdgeS002G017082P08LogH1 q11EdgeS002G017082P08LogH0 q11EdgeS002G017082P08LogH1_exact hBridge32
theorem q11EdgeS002G017082P08LogP0_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P08LogP0 := by
  have hBridge1 : q11EdgeS002G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P08LogP1_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P08LogP1 := by
  have hBridge1 : q11EdgeS002G017082P08LogP1 = N3.frac (8389407877715090762649) (209912512607972449086361) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8389407877715090762649 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 1 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP0 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8389407877715090762649 : Int) * 209912512607972449086361 = (8389407877715090762649 : Int) * 209912512607972449086361 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP0 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 0 q11EdgeS002G017082P08LogP0 q11EdgeS002G017082P08LogP1 q11EdgeS002G017082P08LogP0_exact hBridge19
theorem q11EdgeS002G017082P08LogP2_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P08LogP2 := by
  have hBridge1 : q11EdgeS002G017082P08LogP2 = N3.frac (70382164538668023283386270771171928453497201) (44063262949392192398650783745731818343636222321) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP1 = N3.frac (8389407877715090762649) (209912512607972449086361) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44063262949392192398650783745731818343636222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8389407877715090762649 : Int) * (8389407877715090762649 : Int) * (44063262949392192398650783745731818343636222321 : Int) = (70382164538668023283386270771171928453497201 : Int) * 209912512607972449086361 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP1 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (70382164538668023283386270771171928453497201) (44063262949392192398650783745731818343636222321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44063262949392192398650783745731818343636222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44063262949392192398650783745731818343636222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70382164538668023283386270771171928453497201 : Int) * 44063262949392192398650783745731818343636222321 = (70382164538668023283386270771171928453497201 : Int) * 44063262949392192398650783745731818343636222321 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP1 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 1 q11EdgeS002G017082P08LogP1 q11EdgeS002G017082P08LogP2 q11EdgeS002G017082P08LogP1_exact hBridge19
theorem q11EdgeS002G017082P08LogP3_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P08LogP3 := by
  have hBridge1 : q11EdgeS002G017082P08LogP3 = N3.frac (590464685631341221338503703261670618506063197948163653594276845449) (9249430239412693869666373152494695684242205872260363565581601924863881) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP2 = N3.frac (70382164538668023283386270771171928453497201) (44063262949392192398650783745731818343636222321) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (44063262949392192398650783745731818343636222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9249430239412693869666373152494695684242205872260363565581601924863881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70382164538668023283386270771171928453497201 : Int) * (8389407877715090762649 : Int) * (9249430239412693869666373152494695684242205872260363565581601924863881 : Int) = (590464685631341221338503703261670618506063197948163653594276845449 : Int) * 44063262949392192398650783745731818343636222321 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP2 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (590464685631341221338503703261670618506063197948163653594276845449) (9249430239412693869666373152494695684242205872260363565581601924863881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9249430239412693869666373152494695684242205872260363565581601924863881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9249430239412693869666373152494695684242205872260363565581601924863881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (590464685631341221338503703261670618506063197948163653594276845449 : Int) * 9249430239412693869666373152494695684242205872260363565581601924863881 = (590464685631341221338503703261670618506063197948163653594276845449 : Int) * 9249430239412693869666373152494695684242205872260363565581601924863881 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP2 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 2 q11EdgeS002G017082P08LogP2 q11EdgeS002G017082P08LogP3 q11EdgeS002G017082P08LogP2_exact hBridge19
theorem q11EdgeS002G017082P08LogP4_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P08LogP4 := by
  have hBridge1 : q11EdgeS002G017082P08LogP4 = N3.frac (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401) (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP3 = N3.frac (590464685631341221338503703261670618506063197948163653594276845449) (9249430239412693869666373152494695684242205872260363565581601924863881) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (9249430239412693869666373152494695684242205872260363565581601924863881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (590464685631341221338503703261670618506063197948163653594276845449 : Int) * (8389407877715090762649 : Int) * (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 : Int) = (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401 : Int) * 9249430239412693869666373152494695684242205872260363565581601924863881 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP3 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401) (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401 : Int) * 1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 = (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401 : Int) * 1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP3 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 3 q11EdgeS002G017082P08LogP3 q11EdgeS002G017082P08LogP4 q11EdgeS002G017082P08LogP3_exact hBridge19
theorem q11EdgeS002G017082P08LogP5_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P08LogP5 := by
  have hBridge1 : q11EdgeS002G017082P08LogP5 = N3.frac (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249) (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP4 = N3.frac (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401) (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4953649085148138602737461277560831804828127396523470658400269728346345881206767314834401 : Int) * (8389407877715090762649 : Int) * (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 : Int) = (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249 : Int) * 1941571141747278730177850848903791991503148497548383061391666344963508408268872447047738627041 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP4 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249) (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249 : Int) * 407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 = (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249 : Int) * 407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP4 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 4 q11EdgeS002G017082P08LogP4 q11EdgeS002G017082P08LogP5 q11EdgeS002G017082P08LogP4_exact hBridge19
theorem q11EdgeS002G017082P08LogP6_exact : (q11EdgeS002G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P08LogP6 := by
  have hBridge1 : q11EdgeS002G017082P08LogP6 = N3.frac (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601) (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161) := rfl
  have hBridge2 : q11EdgeS002G017082P08LogP5 = N3.frac (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249) (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801) := rfl
  have hBridge3 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hInt4 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge8 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge10 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge9.trans hBridge8
  have hInt11 : (407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41558182658377946407887534977525614114190299697358867897308098542257307358313056506582349895601494702231088249 : Int) * (8389407877715090762649 : Int) * (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 : Int) = (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601 : Int) * 407560076771301109539298092499002347843565316652343693398339251558333243816029306592089580868352003385504148978887801 * 209912512607972449086361 := rfl
  have hBridge15 : (q11EdgeS002G017082P08LogP5 * (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601) (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601 : Int) * 85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 = (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601 : Int) * 85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 := rfl
  have hBridge19 : (q11EdgeS002G017082P08LogP5 * (q11EdgeS002G017082P08LogY ^ 2)) = q11EdgeS002G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08LogY ^ 2) 5 q11EdgeS002G017082P08LogP5 q11EdgeS002G017082P08LogP6 q11EdgeS002G017082P08LogP5_exact hBridge19
def q11EdgeS002G017082P08LogPositive : QI := ⟨((79125828363 : Rat) / 274877906944), ((316503317187 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P08LogPositive_exact : logPos q11EdgeS002G017082P08LogArgument q11EdgeS002G017082P08LogK = q11EdgeS002G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P08LogArgument q11EdgeS002G017082P08LogK q11EdgeS002G017082P08LogDown q11EdgeS002G017082P08LogUp q11EdgeS002G017082P08LogY q11EdgeS002G017082P08LogH0 q11EdgeS002G017082P08LogP6 q11EdgeS002G017082P08LogPositive
    q11EdgeS002G017082P08LogDown_exact q11EdgeS002G017082P08LogUp_exact q11EdgeS002G017082P08LogY_exact q11EdgeS002G017082P08LogH0_exact q11EdgeS002G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08LogDown = N3.frac (183284196037) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G017082P08LogUp = N3.frac (733136784149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P08LogY = N3.frac (-91593710907) (458162102981) := rfl
  have hBridge7 : q11EdgeS002G017082P08LogH0 = N3.frac (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252) (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385) := rfl
  have hBridge8 : q11EdgeS002G017082P08LogP6 = N3.frac (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601) (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183284196037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183284196036 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458162102981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458162102980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91593710907 : Int) * 1 < (0 : Int) * 458162102981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91593710906 rfl
  have hBridge16 : q11EdgeS002G017082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P08LogY) = N3.frac (91593710907) (458162102981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91593710907) (458162102981))
  have hInt18 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91593710907 : Int) * (159052607550922151654194753870859452470039427291852159313462855290179444828723547946295105109788308947561240719013486252 : Int) * (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) = (-14568218555023688839876726119923519901169098382261752596741024360531471665795860780416307419135128865711325705095558077999906950564 : Int) * 458162102981 * 156910629556950927172629765612115903919772646911152321958360611849958298869171283037954488634315521303419097356871803385 := rfl
  have hBridge22 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0) = N3.frac (-14568218555023688839876726119923519901169098382261752596741024360531471665795860780416307419135128865711325705095558077999906950564) (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14568218555023688839876726119923519901169098382261752596741024360531471665795860780416307419135128865711325705095558077999906950564 : Int) * (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) = (-29136437110047377679753452239847039802338196764523505193482048721062943331591721560832614838270257731422651410191116155999813901128 : Int) * 1 * 71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) = N3.frac (-29136437110047377679753452239847039802338196764523505193482048721062943331591721560832614838270257731422651410191116155999813901128) (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39196665794929456094041976923540346403954590311515893674622075929248747285340000288083026837182728379438475113658932519746263019370950608723574255321941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91593710907 : Int) * (348648544977718616168901472796665152434949932229861622417181215742034962913348440761117351650715511583239499607645499430814632011601 : Int) * (39196665794929456094041976923540346403954590311515893674622075929248747285340000288083026837182728379438475113658932519746263019370950608723574255321941 : Int) = (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 458162102981 * 85551959753761963436254469586344598488310888696077511587307230099316146750852082317138343502863563785398642684293569192796901480160378382161 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) = N3.frac (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107) (39196665794929456094041976923540346403954590311515893674622075929248747285340000288083026837182728379438475113658932519746263019370950608723574255321941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458162102981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91593710907 : Int) * (-91593710907 : Int) * (209912512607972449086361 : Int) = (8389407877715090762649 : Int) * 458162102981 * 458162102981 := rfl
  have hBridge37 : (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) = N3.frac (8389407877715090762649) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P08LogY ^ 2) = (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogY) := pow_two q11EdgeS002G017082P08LogY
  have hBridge39 : (q11EdgeS002G017082P08LogY ^ 2) = N3.frac (8389407877715090762649) (209912512607972449086361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 209912512607972449086361 - (8389407877715090762649 : Int) * 1) * (209912512607972449086361 : Int) = (201523104730257358323712 : Int) * 1 * 209912512607972449086361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2)) = N3.frac (201523104730257358323712) (209912512607972449086361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39196665794929456094041976923540346403954590311515893674622075929248747285340000288083026837182728379438475113658932519746263019370950608723574255321941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (209912512607972449086361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37630123559239702166359226707443692461250367519321640337011798101960541140748957925083594178053789555487624713187285863403197743329880783565655556227072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201523104730257358323712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 209912512607972449086361 * (37630123559239702166359226707443692461250367519321640337011798101960541140748957925083594178053789555487624713187285863403197743329880783565655556227072 : Int) = (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 39196665794929456094041976923540346403954590311515893674622075929248747285340000288083026837182728379438475113658932519746263019370950608723574255321941 * (201523104730257358323712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))) = N3.frac (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107) (37630123559239702166359226707443692461250367519321640337011798101960541140748957925083594178053789555487624713187285863403197743329880783565655556227072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37630123559239702166359226707443692461250367519321640337011798101960541140748957925083594178053789555487624713187285863403197743329880783565655556227072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * (18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 : Int) = (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 1 * 37630123559239702166359226707443692461250367519321640337011798101960541140748957925083594178053789555487624713187285863403197743329880783565655556227072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2)))) = N3.frac (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107) (18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G017082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G017082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733136784149 : Int) * 274877906944 - (183284196037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733136784148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183284196037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (733136784148 : Int) = (1 : Int) * 1099511627776 * (183284196037 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) / q11EdgeS002G017082P08LogDown) = N3.frac (1) (733136784148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29136437110047377679753452239847039802338196764523505193482048721062943331591721560832614838270257731422651410191116155999813901128 : Int) * 18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 - (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685) * (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) = (-2935832645891912770197808718571241489343630520531654411932361321311289003545912881307770576199784780479568967720307524486847800307677455177034526422334763 : Int) * 71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 * 18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) = N3.frac (-2935832645891912770197808718571241489343630520531654411932361321311289003545912881307770576199784780479568967720307524486847800307677455177034526422334763) (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2935832645891912770197808718571241489343630520531654411932361321311289003545912881307770576199784780479568967720307524486847800307677455177034526422334763 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) * (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Int) = (198858838899697462395191744413849488104927662438042642734107727909862326675847324336280506262156272987091567622583807211630631274573741861345438044736652330772620810437 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogK : Rat) * L2.lo)) = N3.frac (198858838899697462395191744413849488104927662438042642734107727909862326675847324336280506262156272987091567622583807211630631274573741861345438044736652330772620810437) (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29136437110047377679753452239847039802338196764523505193482048721062943331591721560832614838270257731422651410191116155999813901128 : Int) * 18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 + (31934014036835345685766457383104272765807891215681187316293286824506747880971703574432997753397095807655848593606021801805668451976169864232107 : Int) * 71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685) * (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) = (-2935832621302721961834592540531069304353340490859578175857847087765458148675717012959558823886376510363805195825304107410211012917312747155383730963612373 : Int) * 71890504017885293099629829836964139272998777016214321690463682240334763047052829225363202953266461921863799830621164090493554390685 * 18815061779619851083179613353721846230625183759660820168505899050980270570374478962541797089026894777743812356593642931701598871664940391782827778113536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) = N3.frac (-2935832621302721961834592540531069304353340490859578175857847087765458148675717012959558823886376510363805195825304107410211012917312747155383730963612373) (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733136784148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2935832621302721961834592540531069304353340490859578175857847087765458148675717012959558823886376510363805195825304107410211012917312747155383730963612373 : Int) * 733136784148 + (1 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) * (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) = (-2935832621292841406197799774676916197509954699176303969037602704617062470266181850739430785143745855310810313574807008925769149265020926335966473938404053 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 * 733136784148 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) / q11EdgeS002G017082P08LogDown)) = N3.frac (-2935832621292841406197799774676916197509954699176303969037602704617062470266181850739430785143745855310810313574807008925769149265020926335966473938404053) (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2935832621292841406197799774676916197509954699176303969037602704617062470266181850739430785143745855310810313574807008925769149265020926335966473938404053 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360) * (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Int) = (198858841245647719125009396418041738785917878931318604962267566819173234902299751409088504464063726483007671560188317523759653758394188006381483886861754569507475384123 : Int) * 7243798785153642667024151141182910798790695747469415764874771134627404169594174400578591879275354489431367757288552528705115565591002050836388694573711360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) / q11EdgeS002G017082P08LogDown)) + ((q11EdgeS002G017082P08LogK : Rat) * L2.hi)) = N3.frac (198858841245647719125009396418041738785917878931318604962267566819173234902299751409088504464063726483007671560188317523759653758394188006381483886861754569507475384123) (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316503313452 : Int) * 690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 ≤ (198858838899697462395191744413849488104927662438042642734107727909862326675847324336280506262156272987091567622583807211630631274573741861345438044736652330772620810437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514766335225928724471039802295719999931487813062779299859044582912727712416054233649000539359683206725628245288357220919339438411527495385594414384788683017198199898112 rfl
  have hInt115 : (198858838899697462395191744413849488104927662438042642734107727909862326675847324336280506262156272987091567622583807211630631274573741861345438044736652330772620810437 : Int) * 1099511627776 < ((316503313452 : Int)+1) * 690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176056150235653713714094240556959328871640977551293095930556851282543223557511287646412657134929915206531918332453528964800153338713026125139065551211316982801800101887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogK : Rat) * L2.lo))) = N3.frac (316503313452) 1099511627776 := root129_rdn_cert (316503313452 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316503317187 : Int)-1) * 690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 < (198858841245647719125009396418041738785917878931318604962267566819173234902299751409088504464063726483007671560188317523759653758394188006381483886861754569507475384123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383191080204009731968254112691703685101079448373169805773666444310710099771450686667470129876023120807115556589376500859225207252547120376308206902570394197330596200447 rfl
  have hInt119 : (198858841245647719125009396418041738785917878931318604962267566819173234902299751409088504464063726483007671560188317523759653758394188006381483886861754569507475384123 : Int) * 1099511627776 ≤ (316503317187 : Int) * 690822485461582438185134042852679328803128790614072395789601434195270935973565521295413196494613121932160163620810749884139591750240521510733479936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307631405257572706216879930160975643702049342240902590015934989884560836202114834627943066618590001125044607031434249024914384497693401134425273033429605802669403799552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) / q11EdgeS002G017082P08LogDown)) + ((q11EdgeS002G017082P08LogK : Rat) * L2.hi))) = N3.frac (316503317187) 1099511627776 := root129_rup_cert (316503317187 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P08LogPositive.lo = N3.frac (79125828363) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G017082P08LogPositive.hi = N3.frac (316503317187) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316503313452 : Int) * 274877906944 = (79125828363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogK : Rat) * L2.lo))) = q11EdgeS002G017082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316503317187 : Int) * 1099511627776 = (316503317187 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P08LogY * q11EdgeS002G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P08LogY) * q11EdgeS002G017082P08LogP6) / ((1 : Rat) - (q11EdgeS002G017082P08LogY ^ 2))))) + ((q11EdgeS002G017082P08LogUp - q11EdgeS002G017082P08LogDown) / q11EdgeS002G017082P08LogDown)) + ((q11EdgeS002G017082P08LogK : Rat) * L2.hi))) = q11EdgeS002G017082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P08LogValue : QI := ⟨((79125828363 : Rat) / 274877906944), ((316503317187 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P08LogValue_exact : logI q11EdgeS002G017082P08LogArgument = q11EdgeS002G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P08LogArgument q11EdgeS002G017082P08LogK q11EdgeS002G017082P08LogPositive q11EdgeS002G017082P08LogValue q11EdgeS002G017082P08LogK_exact q11EdgeS002G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08LogArgument = N3.frac (131697384923455754516582328446975804275121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (131697384923455754516582328446975804275121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131697384923455754516582328446975804275120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P08LogPositive.lo = N3.frac (79125828363) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G017082P08LogPositive.hi = N3.frac (316503317187) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G017082P08LogValue.lo = N3.frac (79125828363) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G017082P08LogValue.hi = N3.frac (316503317187) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79125828363 : Int) * 274877906944 = (79125828363 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G017082P08LogPositive.lo = q11EdgeS002G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316503317187 : Int) * 1099511627776 = (316503317187 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G017082P08LogPositive.hi = q11EdgeS002G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P08AtanMagnitude : Rat := ((358918875226257831239 : Rat) / 53615538137500000000)
def q11EdgeS002G017082P08AtanReduced : Rat := ((53615538137500000000 : Rat) / 358918875226257831239)
def q11EdgeS002G017082P08AtanRatio : Rat := ((-144456722676257831239 : Rat) / 1489291039042531324956)
def q11EdgeS002G017082P08AtanDown : Rat := ((-106649299653 : Rat) / 1099511627776)
def q11EdgeS002G017082P08AtanUp : Rat := ((-26662324913 : Rat) / 274877906944)
def q11EdgeS002G017082P08AtanIndex : Nat := 1
theorem q11EdgeS002G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P08AtanArgument = q11EdgeS002G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P08AtanArgument = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (358918875226257831239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358918875226257831239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P08AtanMagnitude = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (358918875226257831239 : Int) * 53615538137500000000 = (358918875226257831239 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082P08AtanArgument = q11EdgeS002G017082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P08AtanMagnitude = q11EdgeS002G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P08AtanMagnitude = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (358918875226257831239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305303337088757831238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (358918875226257831239 : Int) = (53615538137500000000 : Int) * 1 * (358918875226257831239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P08AtanMagnitude) = N3.frac (53615538137500000000) (358918875226257831239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P08AtanReduced = N3.frac (53615538137500000000) (358918875226257831239) := rfl
  have hInt14 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 358918875226257831239 = (53615538137500000000 : Int) * 358918875226257831239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P08AtanMagnitude) = q11EdgeS002G017082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P08AtanIndex_exact : atIdx q11EdgeS002G017082P08AtanReduced = q11EdgeS002G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P08AtanReduced = N3.frac (53615538137500000000) (358918875226257831239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (358918875226257831239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358918875226257831238 rfl
  have hInt12 : (1 : Int) * 358918875226257831239 ≤ (53615538137500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70005429873742168761 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G017082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (358918875226257831239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358918875226257831238 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (53615538137500000000 : Int) * 8 < (3 : Int) * 358918875226257831239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647832320578773493716 rfl
  have hBridge25 : q11EdgeS002G017082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G017082P08AtanIndex]
theorem q11EdgeS002G017082P08AtanRatio_exact : (q11EdgeS002G017082P08AtanReduced - (q11EdgeS002G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P08AtanReduced * ((q11EdgeS002G017082P08AtanIndex : Rat) / 4)) = q11EdgeS002G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P08AtanReduced = N3.frac (53615538137500000000) (358918875226257831239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G017082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G017082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1435675500905031324956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 4 - (1 : Int) * 358918875226257831239) * (1435675500905031324956 : Int) = (-144456722676257831239 : Int) * 358918875226257831239 * 4 := rfl
  have hBridge16 : (q11EdgeS002G017082P08AtanReduced - ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-144456722676257831239) (1435675500905031324956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (1 : Int) * (358918875226257831239 : Int) = (13403884534375000000 : Int) * 358918875226257831239 * 4 := rfl
  have hBridge22 : (q11EdgeS002G017082P08AtanReduced * ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (13403884534375000000) (358918875226257831239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 358918875226257831239 + (13403884534375000000 : Int) * 1) * (358918875226257831239 : Int) = (372322759760632831239 : Int) * 1 * 358918875226257831239 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P08AtanReduced * ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (372322759760632831239) (358918875226257831239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1435675500905031324956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (358918875226257831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1489291039042531324956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372322759760632831239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-144456722676257831239 : Int) * 358918875226257831239 * (1489291039042531324956 : Int) = (-144456722676257831239 : Int) * 1435675500905031324956 * (372322759760632831239 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P08AtanReduced - ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P08AtanReduced * ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-144456722676257831239) (1489291039042531324956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P08AtanRatio = N3.frac (-144456722676257831239) (1489291039042531324956) := rfl
  have hInt35 : (1489291039042531324956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1489291039042531324956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-144456722676257831239 : Int) * 1489291039042531324956 = (-144456722676257831239 : Int) * 1489291039042531324956 := rfl
  have hBridge38 : ((q11EdgeS002G017082P08AtanReduced - ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P08AtanReduced * ((q11EdgeS002G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P08AtanDown_exact : rdn q11EdgeS002G017082P08AtanRatio = q11EdgeS002G017082P08AtanDown := by
  have hBridge1 : q11EdgeS002G017082P08AtanRatio = N3.frac (-144456722676257831239) (1489291039042531324956) := rfl
  have hInt2 : 0 < (1489291039042531324956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106649299653 : Int) * 1489291039042531324956 ≤ (-144456722676257831239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416186393011168145804 rfl
  have hInt4 : (-144456722676257831239 : Int) * 1099511627776 < ((-106649299653 : Int)+1) * 1489291039042531324956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073104646031363179151 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P08AtanRatio) = N3.frac (-106649299653) 1099511627776 := root129_rdn_cert (-106649299653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106649299653 : Int) * 1099511627776 = (-106649299653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P08AtanRatio) = q11EdgeS002G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P08AtanUp_exact : rup q11EdgeS002G017082P08AtanRatio = q11EdgeS002G017082P08AtanUp := by
  have hBridge1 : q11EdgeS002G017082P08AtanRatio = N3.frac (-144456722676257831239) (1489291039042531324956) := rfl
  have hInt2 : 0 < (1489291039042531324956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106649299652 : Int)-1) * 1489291039042531324956 < (-144456722676257831239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416186393011168145803 rfl
  have hInt4 : (-144456722676257831239 : Int) * 1099511627776 ≤ (-106649299652 : Int) * 1489291039042531324956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1073104646031363179152 rfl
  have hBridge5 : (rup q11EdgeS002G017082P08AtanRatio) = N3.frac (-106649299652) 1099511627776 := root129_rup_cert (-106649299652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P08AtanUp = N3.frac (-26662324913) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106649299652 : Int) * 274877906944 = (-26662324913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P08AtanRatio) = q11EdgeS002G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P08AtanH0 : Rat := ((991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G017082P08AtanH1 : Rat := ((817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G017082P08AtanH2 : Rat := ((135139585396757714332378446164862639833191832921941001588334776724987557957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G017082P08AtanH3 : Rat := ((15959781195061270945513045022246815712158498236951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G017082P08AtanH4 : Rat := ((13195817357712642448484255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P08AtanP1 : Rat := ((11374073116475385920409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082P08AtanP2 : Rat := ((129369539258928097890323837022211112082727281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082P08AtanP3 : Rat := ((1471458598575781098684842464794640153214487474075632365429118977929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082P08AtanP4 : Rat := ((16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082P08AtanP5 : Rat := ((190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082P08AtanP6 : Rat := ((2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082P08AtanH6_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 6 0 = q11EdgeS002G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P08AtanH5_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 5 1 = q11EdgeS002G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11374073116475385920409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH6)) = q11EdgeS002G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 5 0 q11EdgeS002G017082P08AtanH6 q11EdgeS002G017082P08AtanH5 q11EdgeS002G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a2cdfce73022986 : q11EdgeS002G017082P08AtanH4 = N3.frac (13195817357712642448484255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanH4_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 4 2 = q11EdgeS002G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH4 = N3.frac (13195817357712642448484255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a2cdfce73022986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11374073116475385920409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11374073116475385920409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH5) = N3.frac (-11374073116475385920409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11374073116475385920409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13195817357712642448484255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH5)) = N3.frac (13195817357712642448484255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13195817357712642448484255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13195817357712642448484255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH5)) = q11EdgeS002G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 4 1 q11EdgeS002G017082P08AtanH5 q11EdgeS002G017082P08AtanH4 q11EdgeS002G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60e0a2659d32b78f : q11EdgeS002G017082P08AtanH3 = N3.frac (15959781195061270945513045022246815712158498236951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanH3_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 3 3 = q11EdgeS002G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH3 = N3.frac (15959781195061270945513045022246815712158498236951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60e0a2659d32b78f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH4 = N3.frac (13195817357712642448484255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a2cdfce73022986
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11374073116475385920409 : Int) * (13195817357712642448484255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16676687939808736389641162518899643436679962255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH4) = N3.frac (-16676687939808736389641162518899643436679962255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16676687939808736389641162518899643436679962255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15959781195061270945513045022246815712158498236951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH4)) = N3.frac (15959781195061270945513045022246815712158498236951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15959781195061270945513045022246815712158498236951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15959781195061270945513045022246815712158498236951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH4)) = q11EdgeS002G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 3 2 q11EdgeS002G017082P08AtanH4 q11EdgeS002G017082P08AtanH3 q11EdgeS002G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca984dc0243a7a9b : q11EdgeS002G017082P08AtanH2 = N3.frac (135139585396757714332378446164862639833191832921941001588334776724987557957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanH2_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 2 4 = q11EdgeS002G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH2 = N3.frac (135139585396757714332378446164862639833191832921941001588334776724987557957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca984dc0243a7a9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH3 = N3.frac (15959781195061270945513045022246815712158498236951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60e0a2659d32b78f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11374073116475385920409 : Int) * (15959781195061270945513045022246815712158498236951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-181527718235575809107092278468417177104885427496331637405780154908832959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH3) = N3.frac (-181527718235575809107092278468417177104885427496331637405780154908832959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-181527718235575809107092278468417177104885427496331637405780154908832959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135139585396757714332378446164862639833191832921941001588334776724987557957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH3)) = N3.frac (135139585396757714332378446164862639833191832921941001588334776724987557957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135139585396757714332378446164862639833191832921941001588334776724987557957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135139585396757714332378446164862639833191832921941001588334776724987557957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH3)) = q11EdgeS002G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 2 3 q11EdgeS002G017082P08AtanH3 q11EdgeS002G017082P08AtanH2 q11EdgeS002G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b6ccdd6c05b52b50 : q11EdgeS002G017082P08AtanH1 = N3.frac (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanH1_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 1 5 = q11EdgeS002G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH1 = N3.frac (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6ccdd6c05b52b50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH2 = N3.frac (135139585396757714332378446164862639833191832921941001588334776724987557957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca984dc0243a7a9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11374073116475385920409 : Int) * (135139585396757714332378446164862639833191832921941001588334776724987557957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1537087525232891568341041894333886274139694433500372238425850554046409367144237304920461676644413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH2) = N3.frac (-1537087525232891568341041894333886274139694433500372238425850554046409367144237304920461676644413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1537087525232891568341041894333886274139694433500372238425850554046409367144237304920461676644413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH2)) = N3.frac (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH2)) = q11EdgeS002G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 1 4 q11EdgeS002G017082P08AtanH2 q11EdgeS002G017082P08AtanH1 q11EdgeS002G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a09edd249bb1d61 : q11EdgeS002G017082P08AtanH0 = N3.frac (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanH0_exact : hsum (-q11EdgeS002G017082P08AtanDown ^ 2) 0 6 = q11EdgeS002G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge8 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (-11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P08AtanH0 = N3.frac (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a09edd249bb1d61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P08AtanH1 = N3.frac (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6ccdd6c05b52b50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11374073116475385920409 : Int) * (817743746253851707017060231192275905299622157806810199714333467349415366324113899844079018440648521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3100359053477268091901681456152836994397908240920228004898104094145872206890083274755497514904725510027198139031483188363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH1) = N3.frac (-3100359053477268091901681456152836994397908240920228004898104094145872206890083274755497514904725510027198139031483188363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3100359053477268091901681456152836994397908240920228004898104094145872206890083274755497514904725510027198139031483188363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH1)) = N3.frac (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P08AtanDown ^ 2)) * q11EdgeS002G017082P08AtanH1)) = q11EdgeS002G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P08AtanDown ^ 2) 0 5 q11EdgeS002G017082P08AtanH1 q11EdgeS002G017082P08AtanH0 q11EdgeS002G017082P08AtanH1_exact hBridge33
theorem q11EdgeS002G017082P08AtanP0_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20f9a9eb80b2b4ee : q11EdgeS002G017082P08AtanP1 = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP1_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP1 = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f9a9eb80b2b4ee
  have hBridge2 : q11EdgeS002G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP0 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11374073116475385920409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11374073116475385920409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP0 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 0 q11EdgeS002G017082P08AtanP0 q11EdgeS002G017082P08AtanP1 q11EdgeS002G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7efcf8f9fe95e9ed : q11EdgeS002G017082P08AtanP2 = N3.frac (129369539258928097890323837022211112082727281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP2_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP2 = N3.frac (129369539258928097890323837022211112082727281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7efcf8f9fe95e9ed
  have hBridge2 : q11EdgeS002G017082P08AtanP1 = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f9a9eb80b2b4ee
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11374073116475385920409 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (129369539258928097890323837022211112082727281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP1 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (129369539258928097890323837022211112082727281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129369539258928097890323837022211112082727281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (129369539258928097890323837022211112082727281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP1 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 1 q11EdgeS002G017082P08AtanP1 q11EdgeS002G017082P08AtanP2 q11EdgeS002G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cefabfd9b529e61a : q11EdgeS002G017082P08AtanP3 = N3.frac (1471458598575781098684842464794640153214487474075632365429118977929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP3_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP3 = N3.frac (1471458598575781098684842464794640153214487474075632365429118977929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cefabfd9b529e61a
  have hBridge2 : q11EdgeS002G017082P08AtanP2 = N3.frac (129369539258928097890323837022211112082727281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7efcf8f9fe95e9ed
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129369539258928097890323837022211112082727281 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1471458598575781098684842464794640153214487474075632365429118977929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP2 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (1471458598575781098684842464794640153214487474075632365429118977929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1471458598575781098684842464794640153214487474075632365429118977929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1471458598575781098684842464794640153214487474075632365429118977929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP2 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 2 q11EdgeS002G017082P08AtanP2 q11EdgeS002G017082P08AtanP3 q11EdgeS002G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f1e7b14d5e91ea2e : q11EdgeS002G017082P08AtanP4 = N3.frac (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP4_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP4 = N3.frac (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1e7b14d5e91ea2e
  have hBridge2 : q11EdgeS002G017082P08AtanP3 = N3.frac (1471458598575781098684842464794640153214487474075632365429118977929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cefabfd9b529e61a
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1471458598575781098684842464794640153214487474075632365429118977929 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP3 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP3 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 3 q11EdgeS002G017082P08AtanP3 q11EdgeS002G017082P08AtanP4 q11EdgeS002G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d89d324376031ca : q11EdgeS002G017082P08AtanP5 = N3.frac (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP5_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP5 = N3.frac (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d89d324376031ca
  have hBridge2 : q11EdgeS002G017082P08AtanP4 = N3.frac (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1e7b14d5e91ea2e
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16736477688067338383479894589650292122114591149008214946183475988945867814336747021652961 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP4 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP4 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 4 q11EdgeS002G017082P08AtanP4 q11EdgeS002G017082P08AtanP5 q11EdgeS002G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62d0da268f5add03 : q11EdgeS002G017082P08AtanP6 = N3.frac (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanP6_exact : (q11EdgeS002G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P08AtanP6 = N3.frac (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62d0da268f5add03
  have hBridge2 : q11EdgeS002G017082P08AtanP5 = N3.frac (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d89d324376031ca
  have hBridge3 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106649299653 : Int) * (-106649299653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11374073116475385920409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P08AtanDown ^ 2) = (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanDown) := pow_two q11EdgeS002G017082P08AtanDown
  have hBridge10 : (q11EdgeS002G017082P08AtanDown ^ 2) = N3.frac (11374073116475385920409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190361920936336833355360151632456683357537363745173054419274856178994250421129256550471737200655958317565181049 : Int) * (11374073116475385920409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P08AtanP5 * (q11EdgeS002G017082P08AtanDown ^ 2)) = N3.frac (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P08AtanP5 * (q11EdgeS002G017082P08AtanDown ^ 2)) = q11EdgeS002G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P08AtanDown ^ 2) 5 q11EdgeS002G017082P08AtanP5 q11EdgeS002G017082P08AtanP6 q11EdgeS002G017082P08AtanP5_exact hBridge19
def q11EdgeS002G017082P08AtanSeries : QI := ⟨((-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001 : Rat) / (385 * 2 ^ 520)), ((-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G017082P08AtanShifted : QI := ⟨((18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247 : Rat) / (36716461181640625 * 2 ^ 520)), ((18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS002G017082P08AtanPositive : QI := ⟨((179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Rat) / (36716461181640625 * 2 ^ 520)), ((179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS002G017082P08AtanValue : QI := ⟨((1564068645773 : Rat) / 1099511627776), ((1564068645775 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b060818b0637a5d6 : q11EdgeS002G017082P08AtanSeries.lo = N3.frac (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daa82db966c51dcb : q11EdgeS002G017082P08AtanSeries.hi = N3.frac (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanSeries_exact : atser q11EdgeS002G017082P08AtanRatio = q11EdgeS002G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P08AtanRatio q11EdgeS002G017082P08AtanDown q11EdgeS002G017082P08AtanUp q11EdgeS002G017082P08AtanH0 q11EdgeS002G017082P08AtanP6 q11EdgeS002G017082P08AtanSeries
    q11EdgeS002G017082P08AtanDown_exact q11EdgeS002G017082P08AtanUp_exact q11EdgeS002G017082P08AtanH0_exact q11EdgeS002G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08AtanDown = N3.frac (-106649299653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P08AtanUp = N3.frac (-26662324913) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082P08AtanH0 = N3.frac (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a09edd249bb1d61
  have hBridge7 : q11EdgeS002G017082P08AtanP6 = N3.frac (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62d0da268f5add03
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-106649299653 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106649299652 rfl
  have hBridge11 : q11EdgeS002G017082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-106649299653 : Int) * (991065844009982538925627199765006734622538821998330824434905748174003462269593776657657963497948339592795523070476301761397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-105696478173673982917176951908705494424322192674925612360984797529821452832249386157346520946274428519945853739900101743986480360895241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) = N3.frac (-105696478173673982917176951908705494424322192674925612360984797529821452832249386157346520946274428519945853739900101743986480360895241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G017082P08AtanDown) = N3.frac (106649299653) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-106649299653) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (106649299653 : Int) * (2165190407322601700782919747797895412668967569235232285129485653686357810128540237880155050698201932217309714210449241388829589129041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (230916040556349274226365052887148934748486814785507312021834451385760958170575566277148557504013944737347458424337993448623816737975964893522773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) = N3.frac (230916040556349274226365052887148934748486814785507312021834451385760958170575566277148557504013944737347458424337993448623816737975964893522773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (230916040556349274226365052887148934748486814785507312021834451385760958170575566277148557504013944737347458424337993448623816737975964893522773 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17762772350488405709720388683626841134498985752731331693987265491212381397736582021319119808001072672103650648025999496047985902921228068732521 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat)) = N3.frac (17762772350488405709720388683626841134498985752731331693987265491212381397736582021319119808001072672103650648025999496047985902921228068732521) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-105696478173673982917176951908705494424322192674925612360984797529821452832249386157346520946274428519945853739900101743986480360895241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (17762772350488405709720388683626841134498985752731331693987265491212381397736582021319119808001072672103650648025999496047985902921228068732521 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) - (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat))) = N3.frac (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-105696478173673982917176951908705494424322192674925612360984797529821452832249386157346520946274428519945853739900101743986480360895241 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (17762772350488405709720388683626841134498985752731331693987265491212381397736582021319119808001072672103650648025999496047985902921228068732521 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-127779201506481744519019802554404139651086176603938230602313796808870936858725042307863872168860729356139105809476837016913587673466780465100414958890029687831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) + (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat))) = N3.frac (-127779201506481744519019802554404139651086176603938230602313796808870936858725042307863872168860729356139105809476837016913587673466780465100414958890029687831) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26662324913 : Int) * 1099511627776 - (-106649299653 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G017082P08AtanUp - q11EdgeS002G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-127779201506481744519019802554404139651086176603938230602313796808870936858725042307863872168860729356139105809476837016913587673466780465100414958890029687831 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) + (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P08AtanUp - q11EdgeS002G017082P08AtanDown)) = N3.frac (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G017082P08AtanSeries.lo = N3.frac (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b060818b0637a5d6
  have hBridge53 : q11EdgeS002G017082P08AtanSeries.hi = N3.frac (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daa82db966c51dcb
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) - (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat))) = q11EdgeS002G017082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G017082P08AtanDown * q11EdgeS002G017082P08AtanH0) + (((-q11EdgeS002G017082P08AtanDown) * q11EdgeS002G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P08AtanUp - q11EdgeS002G017082P08AtanDown)) = q11EdgeS002G017082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5d12f26105c7111a : q11EdgeS002G017082P08AtanShifted.lo = N3.frac (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c48a41224a6075a : q11EdgeS002G017082P08AtanShifted.hi = N3.frac (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanShifted_exact : atanS q11EdgeS002G017082P08AtanReduced = q11EdgeS002G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P08AtanReduced q11EdgeS002G017082P08AtanRatio q11EdgeS002G017082P08AtanIndex q11EdgeS002G017082P08AtanSeries q11EdgeS002G017082P08AtanShifted
    q11EdgeS002G017082P08AtanIndex_exact q11EdgeS002G017082P08AtanRatio_exact q11EdgeS002G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G017082P08AtanSeries.lo = N3.frac (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b060818b0637a5d6
  have hBridge9 : q11EdgeS002G017082P08AtanSeries.hi = N3.frac (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daa82db966c51dcb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-127779201506495421853729678626800624350372569271611794821343399934275307053153275841540129337017145078391266635434356827912567693078737414245664304502953729001 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G017082P08AtanSeries.lo) = N3.frac (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-127779201505279871327148145545322224717615807576225020317387782915790161429269274188418262405114411506459661400580303648431846123652032994463888969047107970071 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G017082P08AtanSeries.hi) = N3.frac (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G017082P08AtanShifted.lo = N3.frac (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d12f26105c7111a
  have hBridge21 : q11EdgeS002G017082P08AtanShifted.hi = N3.frac (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c48a41224a6075a
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G017082P08AtanSeries.lo) = q11EdgeS002G017082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G017082P08AtanSeries.hi) = q11EdgeS002G017082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G017082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cbf5262d0818da33 : q11EdgeS002G017082P08AtanPositive.lo = N3.frac (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_553cd0d4d5f8e63c : q11EdgeS002G017082P08AtanPositive.hi = N3.frac (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P08AtanPositive_exact : atanP q11EdgeS002G017082P08AtanMagnitude = q11EdgeS002G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P08AtanMagnitude q11EdgeS002G017082P08AtanReduced q11EdgeS002G017082P08AtanShifted q11EdgeS002G017082P08AtanPositive
    q11EdgeS002G017082P08AtanReduced_exact q11EdgeS002G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08AtanMagnitude = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (358918875226257831239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305303337088757831238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P08AtanShifted.lo = N3.frac (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d12f26105c7111a
  have hBridge24 : q11EdgeS002G017082P08AtanShifted.hi = N3.frac (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c48a41224a6075a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18687593653407130114850816272420470677993965301612937988607966165955121987997772212715081818554271606942371208740282067275813294893146863137056435207166093990872162067799449 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P08AtanShifted.hi) = N3.frac (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18687593653291206182849275117499064468713494119454171156961585778740430996929802882413005377980500020333599818158320131932358872007974538944430693168845870487965267298886247 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P08AtanShifted.lo) = N3.frac (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P08AtanPositive.lo = N3.frac (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf5262d0818da33
  have hBridge46 : q11EdgeS002G017082P08AtanPositive.hi = N3.frac (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_553cd0d4d5f8e63c
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P08AtanShifted.hi) = q11EdgeS002G017082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P08AtanShifted.lo) = q11EdgeS002G017082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P08AtanValue_exact : atanI q11EdgeS002G017082P08AtanArgument = q11EdgeS002G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P08AtanArgument q11EdgeS002G017082P08AtanMagnitude q11EdgeS002G017082P08AtanPositive q11EdgeS002G017082P08AtanValue
    q11EdgeS002G017082P08AtanMagnitude_exact q11EdgeS002G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08AtanArgument = N3.frac (358918875226257831239) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (358918875226257831239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358918875226257831239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P08AtanPositive.lo = N3.frac (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbf5262d0818da33
  have hBridge10 : q11EdgeS002G017082P08AtanPositive.hi = N3.frac (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_553cd0d4d5f8e63c
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1564068645773 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54676402020069928985361517894680114492261822136010495962187830375584581641591190924269905389992912115750113709219159981180834495685360282976520328908215494640659804828205056 rfl
  have hInt13 : (179272859153947544500302761743523105876958451911480451395048293036374939158880019689922575854094338234824097389531966602897085982540460789915112556063047103816691254446269031 : Int) * 1099511627776 < ((1564068645773 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71349136383931533010146285433182452868078896636647498432918887296116569519988779438735993164554397934559023629691902752674029881331227349576627983282760505359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P08AtanPositive.lo) = N3.frac (1564068645773) 1099511627776 := root129_rdn_cert (1564068645773 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1564068645775 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56110575482110044337796292032525064539207038361635707350482344571385423677514876952720867468406263063672211844548755618230676474941960227082835281245843367635189131995250687 rfl
  have hInt17 : (179272859154063468432934430590464519396216462110278531063496377017452920121923522608583158050476009673247898272886665088492086092120188427777012619986450265482363890776137113 : Int) * 1099511627776 ≤ (1564068645775 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69914962921891417657711511295337502821133680411022287044624373100315727484065093410285031086141046986636925494362307115624187902074627405470313030945132632364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS002G017082P08AtanPositive.hi) = N3.frac (1564068645775) 1099511627776 := root129_rup_cert (1564068645775 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P08AtanValue.lo = N3.frac (1564068645773) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P08AtanValue.hi = N3.frac (1564068645775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564068645773 : Int) * 1099511627776 = (1564068645773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P08AtanPositive.lo) = q11EdgeS002G017082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564068645775 : Int) * 1099511627776 = (1564068645775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P08AtanPositive.hi) = q11EdgeS002G017082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P08 : EV := ⟨⟨((-808191741587 : Rat) / 1099511627776), ((-808191739453 : Rat) / 1099511627776)⟩, ⟨((79125828363 : Rat) / 549755813888), ((316503317187 : Rat) / 2199023255552)⟩, ⟨((1564068645773 : Rat) / 1099511627776), ((1564068645775 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P08AtU_exact : edge q11EdgeS002G017082P08U q11EdgeS002G017082Y = q11EdgeS002G017082P08 := by
  refine q11Edge082_exact q11EdgeS002G017082P08U q11EdgeS002G017082Y q11EdgeS002G017082P08LogArgument q11EdgeS002G017082P08AtanArgument q11EdgeS002G017082P08LogValue q11EdgeS002G017082P08AtanValue q11EdgeS002G017082P08
    q11EdgeS002G017082P08LogArgument_exact q11EdgeS002G017082P08AtanArgument_exact q11EdgeS002G017082P08LogValue_exact q11EdgeS002G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P08U = N3.frac (358918875226257831239) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (358918875226257831239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358918875226257831239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P08LogValue.lo = N3.frac (79125828363) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G017082P08LogValue.hi = N3.frac (316503317187) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79125828363 : Int) * (549755813888 : Int) = (79125828363 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) = N3.frac (79125828363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316503317187 : Int) * (2199023255552 : Int) = (316503317187 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) = N3.frac (316503317187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P08AtanValue.lo = N3.frac (1564068645773) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P08AtanValue.hi = N3.frac (1564068645775) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79125828363 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470629985525 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470629985525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6910521273771378541313235353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (358918875226257831239 : Int) * (-470629985525 : Int) * (6910521273771378541313235353600 : Int) = (-6756719402095320168637138512619 : Int) * 314254124249208805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (-6756719402095320168637138512619) (6910521273771378541313235353600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1564068645773 : Int) * (2159537898053555794160386048 : Int) = (524114888294439122923671875 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.lo) = N3.frac (524114888294439122923671875) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6910521273771378541313235353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6910521273771378541313235353600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6756719402095320168637138512619 : Int) * 2159537898053555794160386048 + (524114888294439122923671875 : Int) * 6910521273771378541313235353600) * (6910521273771378541313235353600 : Int) = (-5079551759553114975281388512619 : Int) * 6910521273771378541313235353600 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.lo)) = N3.frac (-5079551759553114975281388512619) (6910521273771378541313235353600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316503317187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882519938365 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882519938365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1424849747169356400270770176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (358918875226257831239 : Int) * (-1882519938365 : Int) * (1424849747169356400270770176000 : Int) = (-1393138018286536119368331652751 : Int) * 314254124249208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1393138018286536119368331652751) (1424849747169356400270770176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1564068645775 : Int) * (2159537898053555794160386048 : Int) = (524114888295109317150390625 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.hi) = N3.frac (524114888295109317150390625) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1424849747169356400270770176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138210425475427570826264707072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1393138018286536119368331652751 : Int) * 2159537898053555794160386048 + (524114888295109317150390625 : Int) * 1424849747169356400270770176000) * (138210425475427570826264707072000 : Int) = (-101591034922907007281103170316847 : Int) * 1424849747169356400270770176000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.hi)) = N3.frac (-101591034922907007281103170316847) (138210425475427570826264707072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6910521273771378541313235353600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808191741587 : Int) * 6910521273771378541313235353600 ≤ (-5079551759553114975281388512619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4613642174861823372419563257856 rfl
  have hInt80 : (-5079551759553114975281388512619 : Int) * 1099511627776 < ((-808191741587 : Int)+1) * 6910521273771378541313235353600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296879098909555168893672095743 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.lo))) = N3.frac (-808191741587) 1099511627776 := root129_rdn_cert (-808191741587 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138210425475427570826264707072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808191739453 : Int)-1) * 138210425475427570826264707072000 < (-101591034922907007281103170316847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129297154946226837898844572745727 rfl
  have hInt84 : (-101591034922907007281103170316847 : Int) * 1099511627776 ≤ (-808191739453 : Int) * 138210425475427570826264707072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8913270529200732927420134326272 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.hi))) = N3.frac (-808191739453) 1099511627776 := root129_rup_cert (-808191739453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P08.g.lo = N3.frac (-808191741587) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808191741587 : Int) * 1099511627776 = (-808191741587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.lo))) = q11EdgeS002G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P08.g.hi = N3.frac (-808191739453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808191739453 : Int) * 1099511627776 = (-808191739453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P08AtanValue.hi))) = q11EdgeS002G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P08.l.lo = N3.frac (79125828363) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79125828363 : Int) * 549755813888 = (79125828363 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.lo) = q11EdgeS002G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P08.l.hi = N3.frac (316503317187) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316503317187 : Int) * 2199023255552 = (316503317187 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P08LogValue.hi) = q11EdgeS002G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P08.a.lo = N3.frac (1564068645773) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1564068645773 : Int) * 1099511627776 = (1564068645773 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P08AtanValue.lo = q11EdgeS002G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P08.a.hi = N3.frac (1564068645775) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1564068645775 : Int) * 1099511627776 = (1564068645775 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P08AtanValue.hi = q11EdgeS002G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P08_exact : edge (q11EdgeS002G017082X - pinnedEdge 8) q11EdgeS002G017082Y = q11EdgeS002G017082P08 := by
  rw [q11EdgeS002G017082P08U_exact]
  exact q11EdgeS002G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
