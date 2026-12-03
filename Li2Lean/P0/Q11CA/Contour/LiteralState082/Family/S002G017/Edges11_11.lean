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
def q11EdgeS002G017082F02U : Rat := ((1537371841160790849989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082F02LogArgument : Rat := ((2366386803923893648121847466938185101300121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082F02AtanArgument : Rat := ((1537371841160790849989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082F02U_exact : q11EdgeS002G017082X + frequencyEdge 2 = q11EdgeS002G017082F02U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 2 + (5 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (1537371841160790849989 : Int) * 314254124249208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G017082X + frequencyEdge 2) = N3.frac (1537371841160790849989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082F02U = N3.frac (1537371841160790849989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1537371841160790849989 : Int) * 314254124249208805000 = (1537371841160790849989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X + frequencyEdge 2) = q11EdgeS002G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082F02LogArgument_exact : q11EdgeS002G017082F02U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082F02LogArgument := by
  have hBridge1 : q11EdgeS002G017082F02U = N3.frac (1537371841160790849989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1537371841160790849989 : Int) * (1537371841160790849989 : Int) * (98755654607637165478828668489528025000000 : Int) = (2363512177994119931152941216938185101300121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082F02U * q11EdgeS002G017082F02U) = N3.frac (2363512177994119931152941216938185101300121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02U ^ 2) = (q11EdgeS002G017082F02U * q11EdgeS002G017082F02U) := pow_two q11EdgeS002G017082F02U
  have hBridge8 : (q11EdgeS002G017082F02U ^ 2) = N3.frac (2363512177994119931152941216938185101300121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2363512177994119931152941216938185101300121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082F02U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082F02LogArgument = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 = (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082F02U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082F02AtanArgument_exact : q11EdgeS002G017082F02U / q11EdgeS002G017082Y = q11EdgeS002G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G017082F02U = N3.frac (1537371841160790849989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1537371841160790849989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (1537371841160790849989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082F02U / q11EdgeS002G017082Y) = N3.frac (1537371841160790849989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082F02AtanArgument = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1537371841160790849989 : Int) * 53615538137500000000 = (1537371841160790849989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082F02U / q11EdgeS002G017082Y) = q11EdgeS002G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082F02LogK : Int := 5
def q11EdgeS002G017082F02LogDown : Rat := ((411664687877 : Rat) / 549755813888)
def q11EdgeS002G017082F02LogUp : Rat := ((823329375755 : Rat) / 1099511627776)
def q11EdgeS002G017082F02LogY : Rat := ((-138091126011 : Rat) / 961420501765)
theorem q11EdgeS002G017082F02LogK_exact : logRed q11EdgeS002G017082F02LogArgument = q11EdgeS002G017082F02LogK := by
  have hBridge1 : q11EdgeS002G017082F02LogArgument = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3294854501088880313699248260827702146281 : Int) * 2366386803923893648121847466938185101300121 + (-78951430611275655592257347443152777665729 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082F02LogArgument.num = (2366386803923893648121847466938185101300121 : Int) ∧ q11EdgeS002G017082F02LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (3294854501088880313699248260827702146281) (-78951430611275655592257347443152777665729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2366386803923893648121847466938185101300121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2366386803923893648121847466938185101300121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2366386803923893648121847466938185101300121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580090473722194647661258695832448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2366386803923893648121847466938185101300121 : Int) * 1 * (1580090473722194647661258695832448400000000 : Int) = (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (2366386803923893648121847466938185101300121) (1580090473722194647661258695832448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1580090473722194647661258695832448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580090473722194647661258695832448399999999 rfl
  have hInt41 : (4 : Int) * 1580090473722194647661258695832448400000000 < (2366386803923893648121847466938185101300121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778798516882902353720507617484761703900362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2366386803923893648121847466938185101300121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G017082F02LogDown_exact : rdn (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK) = q11EdgeS002G017082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogArgument = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2366386803923893648121847466938185101300121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK) = N3.frac (2366386803923893648121847466938185101300121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3160180947444389295322517391664896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823329375754 : Int) * 3160180947444389295322517391664896800000000 ≤ (2366386803923893648121847466938185101300121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 933128918711277382318438402855307415760896 rfl
  have hInt18 : (2366386803923893648121847466938185101300121 : Int) * 1099511627776 < ((823329375754 : Int)+1) * 3160180947444389295322517391664896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227052028733111913004078988809589384239103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK)) = N3.frac (823329375754) 1099511627776 := root129_rdn_cert (823329375754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F02LogDown = N3.frac (411664687877) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823329375754 : Int) * 549755813888 = (411664687877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK)) = q11EdgeS002G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F02LogUp_exact : rup (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK) = q11EdgeS002G017082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogArgument = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2366386803923893648121847466938185101300121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (2366386803923893648121847466938185101300121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK) = N3.frac (2366386803923893648121847466938185101300121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3160180947444389295322517391664896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823329375755 : Int)-1) * 3160180947444389295322517391664896800000000 < (2366386803923893648121847466938185101300121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933128918711277382318438402855307415760895 rfl
  have hInt18 : (2366386803923893648121847466938185101300121 : Int) * 1099511627776 ≤ (823329375755 : Int) * 3160180947444389295322517391664896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227052028733111913004078988809589384239104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK)) = N3.frac (823329375755) 1099511627776 := root129_rup_cert (823329375755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F02LogUp = N3.frac (823329375755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823329375755 : Int) * 1099511627776 = (823329375755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082F02LogArgument / pow2z q11EdgeS002G017082F02LogK)) = q11EdgeS002G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F02LogY_exact : logCoordinate q11EdgeS002G017082F02LogDown = q11EdgeS002G017082F02LogY := by
  have hBridge1 : q11EdgeS002G017082F02LogDown = N3.frac (411664687877) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411664687877 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138091126011 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082F02LogDown - (1 : Rat)) = N3.frac (-138091126011) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411664687877 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961420501765 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082F02LogDown + (1 : Rat)) = N3.frac (961420501765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138091126011 : Int) * 549755813888 * (961420501765 : Int) = (-138091126011 : Int) * 549755813888 * (961420501765 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082F02LogDown - (1 : Rat)) / (q11EdgeS002G017082F02LogDown + (1 : Rat))) = N3.frac (-138091126011) (961420501765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082F02LogDown = ((q11EdgeS002G017082F02LogDown - (1 : Rat)) / (q11EdgeS002G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082F02LogDown = N3.frac (-138091126011) (961420501765) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt23 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138091126011 : Int) * 961420501765 = (-138091126011 : Int) * 961420501765 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082F02LogDown = q11EdgeS002G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082F02LogH0 : Rat := ((52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132 : Rat) / 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125)
def q11EdgeS002G017082F02LogH1 : Rat := ((56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901 : Rat) / 168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375)
def q11EdgeS002G017082F02LogH2 : Rat := ((12344028462827763285766327230609230667302061426424987618634828792937744352 : Rat) / 60809439313836476661104158359555508998488823800765342988566153620105203125)
def q11EdgeS002G017082F02LogH3 : Rat := ((9551580081104870317016128469634811808627134505287 : Rat) / 65787629983119285071140131017197582936653513648125)
def q11EdgeS002G017082F02LogH4 : Rat := ((10339245625101580976216564 : Rat) / 91508608740192372443407275)
def q11EdgeS002G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F02LogP1 : Rat := ((19069159082985880772121 : Rat) / 924329381214064368115225)
def q11EdgeS002G017082F02LogP2 : Rat := ((363632828132222917283892640002681899130838641 : Rat) / 854384804975575130794027675548020557618876800625)
def q11EdgeS002G017082F02LogP3 : Rat := ((6934172247449422353340214928392033233250152699527549400191342327561 : Rat) / 789732978101772424170183874799422194785569140269679779072287709352015625)
def q11EdgeS002G017082F02LogP4 : Rat := ((132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881 : Rat) / 729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625)
def q11EdgeS002G017082F02LogP5 : Rat := ((2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601 : Rat) / 674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625)
def q11EdgeS002G017082F02LogP6 : Rat := ((48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721 : Rat) / 623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625)
theorem q11EdgeS002G017082F02LogH6_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 6 0 = q11EdgeS002G017082F02LogH6 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082F02LogH5_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 5 1 = q11EdgeS002G017082F02LogH5 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 924329381214064368115225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH6)) = q11EdgeS002G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 5 0 q11EdgeS002G017082F02LogH6 q11EdgeS002G017082F02LogH5 q11EdgeS002G017082F02LogH6_exact hBridge32
theorem q11EdgeS002G017082F02LogH4_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 4 2 = q11EdgeS002G017082F02LogH4 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH4 = N3.frac (10339245625101580976216564) (91508608740192372443407275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10167623193354708049267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (1 : Int) * (10167623193354708049267475 : Int) = (19069159082985880772121 : Int) * 924329381214064368115225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH5) = N3.frac (19069159082985880772121) (10167623193354708049267475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10167623193354708049267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91508608740192372443407275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10167623193354708049267475 + (19069159082985880772121 : Int) * 9) * (91508608740192372443407275 : Int) = (10339245625101580976216564 : Int) * 9 * 10167623193354708049267475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH5)) = N3.frac (10339245625101580976216564) (91508608740192372443407275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91508608740192372443407275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91508608740192372443407275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10339245625101580976216564 : Int) * 91508608740192372443407275 = (10339245625101580976216564 : Int) * 91508608740192372443407275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH5)) = q11EdgeS002G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 4 1 q11EdgeS002G017082F02LogH5 q11EdgeS002G017082F02LogH4 q11EdgeS002G017082F02LogH5_exact hBridge32
theorem q11EdgeS002G017082F02LogH3_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 3 3 = q11EdgeS002G017082F02LogH3 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH3 = N3.frac (9551580081104870317016128469634811808627134505287) (65787629983119285071140131017197582936653513648125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH4 = N3.frac (10339245625101580976216564) (91508608740192372443407275) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91508608740192372443407275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9398232854731326438734304431028226133807644806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (10339245625101580976216564 : Int) * (9398232854731326438734304431028226133807644806875 : Int) = (21906746624791982611689148372369382117069956916 : Int) * 924329381214064368115225 * 91508608740192372443407275 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH4) = N3.frac (21906746624791982611689148372369382117069956916) (9398232854731326438734304431028226133807644806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9398232854731326438734304431028226133807644806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65787629983119285071140131017197582936653513648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9398232854731326438734304431028226133807644806875 + (21906746624791982611689148372369382117069956916 : Int) * 7) * (65787629983119285071140131017197582936653513648125 : Int) = (9551580081104870317016128469634811808627134505287 : Int) * 7 * 9398232854731326438734304431028226133807644806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH4)) = N3.frac (9551580081104870317016128469634811808627134505287) (65787629983119285071140131017197582936653513648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65787629983119285071140131017197582936653513648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65787629983119285071140131017197582936653513648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9551580081104870317016128469634811808627134505287 : Int) * 65787629983119285071140131017197582936653513648125 = (9551580081104870317016128469634811808627134505287 : Int) * 65787629983119285071140131017197582936653513648125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH4)) = q11EdgeS002G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 3 2 q11EdgeS002G017082F02LogH4 q11EdgeS002G017082F02LogH3 q11EdgeS002G017082F02LogH4_exact hBridge32
theorem q11EdgeS002G017082F02LogH2_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 2 4 = q11EdgeS002G017082F02LogH2 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH2 = N3.frac (12344028462827763285766327230609230667302061426424987618634828792937744352) (60809439313836476661104158359555508998488823800765342988566153620105203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH3 = N3.frac (9551580081104870317016128469634811808627134505287) (65787629983119285071140131017197582936653513648125) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65787629983119285071140131017197582936653513648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (9551580081104870317016128469634811808627134505287 : Int) * (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) = (182140600060467953545495558698128867604296666271919020921598068916703727 : Int) * 924329381214064368115225 * 65787629983119285071140131017197582936653513648125 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH3) = N3.frac (182140600060467953545495558698128867604296666271919020921598068916703727) (60809439313836476661104158359555508998488823800765342988566153620105203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60809439313836476661104158359555508998488823800765342988566153620105203125 + (182140600060467953545495558698128867604296666271919020921598068916703727 : Int) * 5) * (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) = (12344028462827763285766327230609230667302061426424987618634828792937744352 : Int) * 5 * 60809439313836476661104158359555508998488823800765342988566153620105203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH3)) = N3.frac (12344028462827763285766327230609230667302061426424987618634828792937744352) (60809439313836476661104158359555508998488823800765342988566153620105203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12344028462827763285766327230609230667302061426424987618634828792937744352 : Int) * 60809439313836476661104158359555508998488823800765342988566153620105203125 = (12344028462827763285766327230609230667302061426424987618634828792937744352 : Int) * 60809439313836476661104158359555508998488823800765342988566153620105203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH3)) = q11EdgeS002G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 2 3 q11EdgeS002G017082F02LogH3 q11EdgeS002G017082F02LogH2 q11EdgeS002G017082F02LogH3_exact hBridge32
theorem q11EdgeS002G017082F02LogH1_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 1 5 = q11EdgeS002G017082F02LogH1 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH1 = N3.frac (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901) (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH2 = N3.frac (12344028462827763285766327230609230667302061426424987618634828792937744352) (60809439313836476661104158359555508998488823800765342988566153620105203125) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60809439313836476661104158359555508998488823800765342988566153620105203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (12344028462827763285766327230609230667302061426424987618634828792937744352 : Int) * (56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125 : Int) = (235390242482568281974533356254562642031711401042543475826646735344511455268859110697633866810592 : Int) * 924329381214064368115225 * 60809439313836476661104158359555508998488823800765342988566153620105203125 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH2) = N3.frac (235390242482568281974533356254562642031711401042543475826646735344511455268859110697633866810592) (56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125 + (235390242482568281974533356254562642031711401042543475826646735344511455268859110697633866810592 : Int) * 3) * (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 : Int) = (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901 : Int) * 3 * 56207951412932669409536880149756738932398997880839103357199108638816583106146783076341372030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH2)) = N3.frac (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901) (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901 : Int) * 168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 = (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901 : Int) * 168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH2)) = q11EdgeS002G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 1 4 q11EdgeS002G017082F02LogH2 q11EdgeS002G017082F02LogH1 q11EdgeS002G017082F02LogH2_exact hBridge32
theorem q11EdgeS002G017082F02LogH0_exact : hsum (q11EdgeS002G017082F02LogY ^ 2) 0 6 = q11EdgeS002G017082F02LogH0 := by
  have hBridge1 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt2 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge6 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge8 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F02LogH0 = N3.frac (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132) (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F02LogH1 = N3.frac (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901) (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375) := rfl
  have hInt19 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19069159082985880772121 : Int) * (56914122140380374255460480218520426858494132083966733784679048844850117471953360408434273630509901 : Int) * (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) = (361768149721134077116140102991562823723135490969381509827425866347671021251466336620226863307626254850865924353605090007 : Int) * 924329381214064368115225 * 168623854238798008228610640449270216797196993642517310071597325916449749318440349229024116090234375 := rfl
  have hBridge23 : ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH1) = N3.frac (361768149721134077116140102991562823723135490969381509827425866347671021251466336620226863307626254850865924353605090007) (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 + (361768149721134077116140102991562823723135490969381509827425866347671021251466336620226863307626254850865924353605090007 : Int) * 1) * (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) = (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132 : Int) * 1 * 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH1)) = N3.frac (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132) (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132 : Int) * 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 = (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132 : Int) * 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F02LogY ^ 2) * q11EdgeS002G017082F02LogH1)) = q11EdgeS002G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 0 5 q11EdgeS002G017082F02LogH1 q11EdgeS002G017082F02LogH0 q11EdgeS002G017082F02LogH1_exact hBridge32
theorem q11EdgeS002G017082F02LogP0_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F02LogP0 := by
  have hBridge1 : q11EdgeS002G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082F02LogP1_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F02LogP1 := by
  have hBridge1 : q11EdgeS002G017082F02LogP1 = N3.frac (19069159082985880772121) (924329381214064368115225) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19069159082985880772121 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 1 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP0 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19069159082985880772121 : Int) * 924329381214064368115225 = (19069159082985880772121 : Int) * 924329381214064368115225 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP0 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 0 q11EdgeS002G017082F02LogP0 q11EdgeS002G017082F02LogP1 q11EdgeS002G017082F02LogP0_exact hBridge19
theorem q11EdgeS002G017082F02LogP2_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F02LogP2 := by
  have hBridge1 : q11EdgeS002G017082F02LogP2 = N3.frac (363632828132222917283892640002681899130838641) (854384804975575130794027675548020557618876800625) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP1 = N3.frac (19069159082985880772121) (924329381214064368115225) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854384804975575130794027675548020557618876800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19069159082985880772121 : Int) * (19069159082985880772121 : Int) * (854384804975575130794027675548020557618876800625 : Int) = (363632828132222917283892640002681899130838641 : Int) * 924329381214064368115225 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP1 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (363632828132222917283892640002681899130838641) (854384804975575130794027675548020557618876800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854384804975575130794027675548020557618876800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854384804975575130794027675548020557618876800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363632828132222917283892640002681899130838641 : Int) * 854384804975575130794027675548020557618876800625 = (363632828132222917283892640002681899130838641 : Int) * 854384804975575130794027675548020557618876800625 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP1 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 1 q11EdgeS002G017082F02LogP1 q11EdgeS002G017082F02LogP2 q11EdgeS002G017082F02LogP1_exact hBridge19
theorem q11EdgeS002G017082F02LogP3_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F02LogP3 := by
  have hBridge1 : q11EdgeS002G017082F02LogP3 = N3.frac (6934172247449422353340214928392033233250152699527549400191342327561) (789732978101772424170183874799422194785569140269679779072287709352015625) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP2 = N3.frac (363632828132222917283892640002681899130838641) (854384804975575130794027675548020557618876800625) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (854384804975575130794027675548020557618876800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (789732978101772424170183874799422194785569140269679779072287709352015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363632828132222917283892640002681899130838641 : Int) * (19069159082985880772121 : Int) * (789732978101772424170183874799422194785569140269679779072287709352015625 : Int) = (6934172247449422353340214928392033233250152699527549400191342327561 : Int) * 854384804975575130794027675548020557618876800625 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP2 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (6934172247449422353340214928392033233250152699527549400191342327561) (789732978101772424170183874799422194785569140269679779072287709352015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (789732978101772424170183874799422194785569140269679779072287709352015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (789732978101772424170183874799422194785569140269679779072287709352015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6934172247449422353340214928392033233250152699527549400191342327561 : Int) * 789732978101772424170183874799422194785569140269679779072287709352015625 = (6934172247449422353340214928392033233250152699527549400191342327561 : Int) * 789732978101772424170183874799422194785569140269679779072287709352015625 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP2 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 2 q11EdgeS002G017082F02LogP2 q11EdgeS002G017082F02LogP3 q11EdgeS002G017082F02LogP2_exact hBridge19
theorem q11EdgeS002G017082F02LogP4_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F02LogP4 := by
  have hBridge1 : q11EdgeS002G017082F02LogP4 = N3.frac (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881) (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP3 = N3.frac (6934172247449422353340214928392033233250152699527549400191342327561) (789732978101772424170183874799422194785569140269679779072287709352015625) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (789732978101772424170183874799422194785569140269679779072287709352015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6934172247449422353340214928392033233250152699527549400191342327561 : Int) * (19069159082985880772121 : Int) * (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 : Int) = (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881 : Int) * 789732978101772424170183874799422194785569140269679779072287709352015625 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP3 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881) (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881 : Int) * 729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 = (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881 : Int) * 729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP3 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 3 q11EdgeS002G017082F02LogP3 q11EdgeS002G017082F02LogP4 q11EdgeS002G017082F02LogP3_exact hBridge19
theorem q11EdgeS002G017082F02LogP5_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F02LogP5 := by
  have hBridge1 : q11EdgeS002G017082F02LogP5 = N3.frac (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601) (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP4 = N3.frac (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881) (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132228833695438770694186818920185408163281202177064338387613760997952473058037267978726881 : Int) * (19069159082985880772121 : Int) * (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 : Int) = (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601 : Int) * 729973394973151550773206235711126479641545427023884459184404008296319261118789390601836000390625 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP4 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601) (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601 : Int) * 674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 = (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601 : Int) * 674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP4 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 4 q11EdgeS002G017082F02LogP4 q11EdgeS002G017082F02LogP5 q11EdgeS002G017082F02LogP4_exact hBridge19
theorem q11EdgeS002G017082F02LogP6_exact : (q11EdgeS002G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F02LogP6 := by
  have hBridge1 : q11EdgeS002G017082F02LogP6 = N3.frac (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721) (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625) := rfl
  have hBridge2 : q11EdgeS002G017082F02LogP5 = N3.frac (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601) (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625) := rfl
  have hBridge3 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hInt4 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge8 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge10 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge9.trans hBridge8
  have hInt11 : (674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2521492665096005720818286499624406977403963877087137808505655482928957459894417821409526717418343888442858084601 : Int) * (19069159082985880772121 : Int) * (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 : Int) = (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721 : Int) * 674735856478262978081241039360473325358782795386714631369294941331613973510449256097926298391281835048488446895009765625 * 924329381214064368115225 := rfl
  have hBridge15 : (q11EdgeS002G017082F02LogP5 * (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721) (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721 : Int) * 623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 = (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721 : Int) * 623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 := rfl
  have hBridge19 : (q11EdgeS002G017082F02LogP5 * (q11EdgeS002G017082F02LogY ^ 2)) = q11EdgeS002G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02LogY ^ 2) 5 q11EdgeS002G017082F02LogP5 q11EdgeS002G017082F02LogP6 q11EdgeS002G017082F02LogP5_exact hBridge19
def q11EdgeS002G017082F02LogPositive : QI := ⟨((873141659127 : Rat) / 274877906944), ((218285414785 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082F02LogPositive_exact : logPos q11EdgeS002G017082F02LogArgument q11EdgeS002G017082F02LogK = q11EdgeS002G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082F02LogArgument q11EdgeS002G017082F02LogK q11EdgeS002G017082F02LogDown q11EdgeS002G017082F02LogUp q11EdgeS002G017082F02LogY q11EdgeS002G017082F02LogH0 q11EdgeS002G017082F02LogP6 q11EdgeS002G017082F02LogPositive
    q11EdgeS002G017082F02LogDown_exact q11EdgeS002G017082F02LogUp_exact q11EdgeS002G017082F02LogY_exact q11EdgeS002G017082F02LogH0_exact q11EdgeS002G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02LogDown = N3.frac (411664687877) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082F02LogUp = N3.frac (823329375755) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082F02LogY = N3.frac (-138091126011) (961420501765) := rfl
  have hBridge7 : q11EdgeS002G017082F02LogH0 = N3.frac (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132) (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125) := rfl
  have hBridge8 : q11EdgeS002G017082F02LogP6 = N3.frac (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721) (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411664687877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411664687876 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961420501765 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961420501764 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138091126011 : Int) * 1 < (0 : Int) * 961420501765 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138091126010 rfl
  have hBridge16 : q11EdgeS002G017082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082F02LogY) = N3.frac (138091126011) (961420501765) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138091126011) (961420501765))
  have hInt18 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138091126011 : Int) * (52316429098547383389371700133748008876349410735746408125263136348881946981556059056160551839436327553584476335269357043132 : Int) * (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) = (-7224434603093053856676055721286701847464312995575553466566346034086531399593078843984824489906899747413105276347128267070091374106452 : Int) * 961420501765 * 51954660948826249312255560030756446052626275244777026615435710482534275960304592719540324976128701298733610410915751953125 := rfl
  have hBridge22 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0) = N3.frac (-7224434603093053856676055721286701847464312995575553466566346034086531399593078843984824489906899747413105276347128267070091374106452) (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7224434603093053856676055721286701847464312995575553466566346034086531399593078843984824489906899747413105276347128267070091374106452 : Int) * (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) = (-14448869206186107713352111442573403694928625991151106933132692068173062799186157687969648979813799494826210552694256534140182748212904 : Int) * 1 * 49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) = N3.frac (-14448869206186107713352111442573403694928625991151106933132692068173062799186157687969648979813799494826210552694256534140182748212904) (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (599616985584231235622114341603756434230165188395725645612019285526079379307986295749807016967873829330934134746787238465935044284586685568046308438720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138091126011 : Int) * (48082744757297773028628272662624115360212867276935885353719857263705312575842506075384401977688666838412897534513429913116461020208721 : Int) * (599616985584231235622114341603756434230165188395725645612019285526079379307986295749807016967873829330934134746787238465935044284586685568046308438720703125 : Int) = (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 961420501765 * 623678176701494563246754606827329512091669149507348342095419706286337349487139991195324972276049089096506151565786126832455237250821250244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) = N3.frac (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931) (599616985584231235622114341603756434230165188395725645612019285526079379307986295749807016967873829330934134746787238465935044284586685568046308438720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961420501765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138091126011 : Int) * (-138091126011 : Int) * (924329381214064368115225 : Int) = (19069159082985880772121 : Int) * 961420501765 * 961420501765 := rfl
  have hBridge37 : (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) = N3.frac (19069159082985880772121) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082F02LogY ^ 2) = (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogY) := pow_two q11EdgeS002G017082F02LogY
  have hBridge39 : (q11EdgeS002G017082F02LogY ^ 2) = N3.frac (19069159082985880772121) (924329381214064368115225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 924329381214064368115225 - (19069159082985880772121 : Int) * 1) * (924329381214064368115225 : Int) = (905260222131078487343104 : Int) * 1 * 924329381214064368115225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2)) = N3.frac (905260222131078487343104) (924329381214064368115225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (599616985584231235622114341603756434230165188395725645612019285526079379307986295749807016967873829330934134746787238465935044284586685568046308438720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (924329381214064368115225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (587246728921018962568292107720914471666937382194094190380541511659761828232750060136835130501958546464098013206475182784477198438929352648923545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (905260222131078487343104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 924329381214064368115225 * (587246728921018962568292107720914471666937382194094190380541511659761828232750060136835130501958546464098013206475182784477198438929352648923545600000000000 : Int) = (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 599616985584231235622114341603756434230165188395725645612019285526079379307986295749807016967873829330934134746787238465935044284586685568046308438720703125 * (905260222131078487343104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))) = N3.frac (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931) (587246728921018962568292107720914471666937382194094190380541511659761828232750060136835130501958546464098013206475182784477198438929352648923545600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (587246728921018962568292107720914471666937382194094190380541511659761828232750060136835130501958546464098013206475182784477198438929352648923545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * (293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 : Int) = (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 1 * 587246728921018962568292107720914471666937382194094190380541511659761828232750060136835130501958546464098013206475182784477198438929352648923545600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2)))) = N3.frac (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931) (293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G017082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G017082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823329375755 : Int) * 549755813888 - (411664687877 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823329375754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411664687877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (823329375754 : Int) = (1 : Int) * 1099511627776 * (411664687877 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) / q11EdgeS002G017082F02LogDown) = N3.frac (1) (823329375754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14448869206186107713352111442573403694928625991151106933132692068173062799186157687969648979813799494826210552694256534140182748212904 : Int) * 293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 - (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625) * (4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000 : Int) = (-1307998654815746481751642811189772396944926097950530164656933140819578903374705828542501290160843562680788006807208358822180477116676600080441253664543807139 : Int) * 49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 * 293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) = N3.frac (-1307998654815746481751642811189772396944926097950530164656933140819578903374705828542501290160843562680788006807208358822180477116676600080441253664543807139) (4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1307998654815746481751642811189772396944926097950530164656933140819578903374705828542501290160843562680788006807208358822180477116676600080441253664543807139 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000) * (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Int) = (140267239270541629440713695410056306620302798141400730021773348608296640774565992999869471352117124734183179464750813028980124555213656065848600252247490511819289973 : Int) * 4521799812691846011775849229451041431835417842894525265930169639780166077392175463053630504865080807773554701689858907440474427979756015396711301120000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogK : Rat) * L2.lo)) = N3.frac (140267239270541629440713695410056306620302798141400730021773348608296640774565992999869471352117124734183179464750813028980124555213656065848600252247490511819289973) (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14448869206186107713352111442573403694928625991151106933132692068173062799186157687969648979813799494826210552694256534140182748212904 : Int) * 293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 + (6639800365234756387145983910731693204134555710922971778348378116995263975680810500945940518764883302909872408686125271703982000460012109132141931 : Int) * 49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625) * (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) = (-6539993273056203152512061572328380462471949736315929243802528050232244286856258490457661633658542973514148005387921443173239093740969772331364403516369178321 : Int) * 49950276198450983601591726688680941196424107141856527124156960466217373862567018754654425158700817649846274880332650075915716259765625 * 293623364460509481284146053860457235833468691097047095190270755829880914116375030068417565250979273232049006603237591392238599219464676324461772800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) = N3.frac (-6539993273056203152512061572328380462471949736315929243802528050232244286856258490457661633658542973514148005387921443173239093740969772331364403516369178321) (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823329375754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6539993273056203152512061572328380462471949736315929243802528050232244286856258490457661633658542973514148005387921443173239093740969772331364403516369178321 : Int) * 823329375754 + (1 : Int) * 22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000) * (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) = (-6539993273028742697766651757233613261233926694291335240305533001691778229029292918161120124006132169822845653816139128928316847894304822752086477116369178321 : Int) * 22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 * 823329375754 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) / q11EdgeS002G017082F02LogDown)) = N3.frac (-6539993273028742697766651757233613261233926694291335240305533001691778229029292918161120124006132169822845653816139128928316847894304822752086477116369178321) (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6539993273028742697766651757233613261233926694291335240305533001691778229029292918161120124006132169822845653816139128928316847894304822752086477116369178321 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000) * (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Int) = (140267239272592390595214881531213620826914321630067901152193305929543670890762263440388788693392300574334419978113175695731930034181087023536357384876091601192176267 : Int) * 22608999063459230058879246147255207159177089214472626329650848198900830386960877315268152524325404038867773508449294537202372139898780076983556505600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) / q11EdgeS002G017082F02LogDown)) + ((q11EdgeS002G017082F02LogK : Rat) * L2.hi)) = N3.frac (140267239272592390595214881531213620826914321630067901152193305929543670890762263440388788693392300574334419978113175695731930034181087023536357384876091601192176267) (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492566636508 : Int) * 44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 ≤ (140267239270541629440713695410056306620302798141400730021773348608296640774565992999869471352117124734183179464750813028980124555213656065848600252247490511819289973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17793975813215984038565303982038029997141475169991833168397296332680249058333926945083004258183996329531088607296785922146607013572324895243224661542885369785090048 rfl
  have hInt115 : (140267239270541629440713695410056306620302798141400730021773348608296640774565992999869471352117124734183179464750813028980124555213656065848600252247490511819289973 : Int) * 1099511627776 < ((3492566636508 : Int)+1) * 44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26364225482602824670183223649319796485626277202025015131702016555797935291199036561300106140889058433882531526393242470826776072167479942615284138457114630214909951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogK : Rat) * L2.lo))) = N3.frac (3492566636508) 1099511627776 := root129_rdn_cert (3492566636508 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492566636560 : Int)-1) * 44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 < (140267239272592390595214881531213620826914321630067901152193305929543670890762263440388788693392300574334419978113175695731930034181087023536357384876091601192176267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20561444891844921288808491062515051679685722498333834624102972284948580787859984797317473450777038268165716442635214646899413617002704207486781291691949525085192191 rfl
  have hInt119 : (140267239272592390595214881531213620826914321630067901152193305929543670890762263440388788693392300574334419978113175695731930034181087023536357384876091601192176267 : Int) * 1099511627776 ≤ (3492566636560 : Int) * 44158201295818808708748527631357826482767752372016848300099312888478184349532963506383110399073054763413620133690028392973383085739804837858508800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23596756403973887419940036568842774803082029873683013675996340603529603561672978709065636948296016495247903691054813746073969468737100630371727508308050474914807808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) / q11EdgeS002G017082F02LogDown)) + ((q11EdgeS002G017082F02LogK : Rat) * L2.hi))) = N3.frac (3492566636560) 1099511627776 := root129_rup_cert (3492566636560 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082F02LogPositive.lo = N3.frac (873141659127) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G017082F02LogPositive.hi = N3.frac (218285414785) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492566636508 : Int) * 274877906944 = (873141659127 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogK : Rat) * L2.lo))) = q11EdgeS002G017082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492566636560 : Int) * 68719476736 = (218285414785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082F02LogY * q11EdgeS002G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F02LogY) * q11EdgeS002G017082F02LogP6) / ((1 : Rat) - (q11EdgeS002G017082F02LogY ^ 2))))) + ((q11EdgeS002G017082F02LogUp - q11EdgeS002G017082F02LogDown) / q11EdgeS002G017082F02LogDown)) + ((q11EdgeS002G017082F02LogK : Rat) * L2.hi))) = q11EdgeS002G017082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082F02LogValue : QI := ⟨((873141659127 : Rat) / 274877906944), ((218285414785 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082F02LogValue_exact : logI q11EdgeS002G017082F02LogArgument = q11EdgeS002G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082F02LogArgument q11EdgeS002G017082F02LogK q11EdgeS002G017082F02LogPositive q11EdgeS002G017082F02LogValue q11EdgeS002G017082F02LogK_exact q11EdgeS002G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02LogArgument = N3.frac (2366386803923893648121847466938185101300121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (2366386803923893648121847466938185101300121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366386803923893648121847466938185101300120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F02LogPositive.lo = N3.frac (873141659127) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G017082F02LogPositive.hi = N3.frac (218285414785) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G017082F02LogValue.lo = N3.frac (873141659127) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G017082F02LogValue.hi = N3.frac (218285414785) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873141659127 : Int) * 274877906944 = (873141659127 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G017082F02LogPositive.lo = q11EdgeS002G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218285414785 : Int) * 68719476736 = (218285414785 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G017082F02LogPositive.hi = q11EdgeS002G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082F02AtanMagnitude : Rat := ((1537371841160790849989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082F02AtanReduced : Rat := ((53615538137500000000 : Rat) / 1537371841160790849989)
def q11EdgeS002G017082F02AtanRatio : Rat := ((53615538137500000000 : Rat) / 1537371841160790849989)
def q11EdgeS002G017082F02AtanDown : Rat := ((9586312503 : Rat) / 274877906944)
def q11EdgeS002G017082F02AtanUp : Rat := ((38345250013 : Rat) / 1099511627776)
def q11EdgeS002G017082F02AtanIndex : Nat := 0
theorem q11EdgeS002G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082F02AtanArgument = q11EdgeS002G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082F02AtanArgument = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (1537371841160790849989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537371841160790849989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082F02AtanMagnitude = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1537371841160790849989 : Int) * 53615538137500000000 = (1537371841160790849989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082F02AtanArgument = q11EdgeS002G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082F02AtanMagnitude = q11EdgeS002G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G017082F02AtanMagnitude = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (1537371841160790849989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483756303023290849988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (1537371841160790849989 : Int) = (53615538137500000000 : Int) * 1 * (1537371841160790849989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082F02AtanMagnitude) = N3.frac (53615538137500000000) (1537371841160790849989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082F02AtanReduced = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hInt14 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 1537371841160790849989 = (53615538137500000000 : Int) * 1537371841160790849989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082F02AtanMagnitude) = q11EdgeS002G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082F02AtanIndex_exact : atIdx q11EdgeS002G017082F02AtanReduced = q11EdgeS002G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G017082F02AtanReduced = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1537371841160790849989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537371841160790849988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 1537371841160790849989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108447536060790849988 rfl
  have hBridge13 : q11EdgeS002G017082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082F02AtanIndex]
theorem q11EdgeS002G017082F02AtanRatio_exact : (q11EdgeS002G017082F02AtanReduced - (q11EdgeS002G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082F02AtanReduced * ((q11EdgeS002G017082F02AtanIndex : Rat) / 4)) = q11EdgeS002G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G017082F02AtanReduced = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 1537371841160790849989) * (1537371841160790849989 : Int) = (53615538137500000000 : Int) * 1537371841160790849989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082F02AtanReduced - ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (1537371841160790849989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1537371841160790849989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082F02AtanReduced * ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082F02AtanReduced * ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (1537371841160790849989 : Int) = (53615538137500000000 : Int) * 1537371841160790849989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F02AtanReduced - ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F02AtanReduced * ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (1537371841160790849989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082F02AtanRatio = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hInt35 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1537371841160790849989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 1537371841160790849989 = (53615538137500000000 : Int) * 1537371841160790849989 := rfl
  have hBridge38 : ((q11EdgeS002G017082F02AtanReduced - ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F02AtanReduced * ((q11EdgeS002G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082F02AtanDown_exact : rdn q11EdgeS002G017082F02AtanRatio = q11EdgeS002G017082F02AtanDown := by
  have hBridge1 : q11EdgeS002G017082F02AtanRatio = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hInt2 : 0 < (1537371841160790849989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38345250012 : Int) * 1537371841160790849989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929554872729807550132 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((38345250012 : Int)+1) * 1537371841160790849989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607816968430983299856 rfl
  have hBridge5 : (rdn q11EdgeS002G017082F02AtanRatio) = N3.frac (38345250012) 1099511627776 := root129_rdn_cert (38345250012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38345250012 : Int) * 274877906944 = (9586312503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082F02AtanRatio) = q11EdgeS002G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082F02AtanUp_exact : rup q11EdgeS002G017082F02AtanRatio = q11EdgeS002G017082F02AtanUp := by
  have hBridge1 : q11EdgeS002G017082F02AtanRatio = N3.frac (53615538137500000000) (1537371841160790849989) := rfl
  have hInt2 : 0 < (1537371841160790849989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38345250013 : Int)-1) * 1537371841160790849989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929554872729807550131 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (38345250013 : Int) * 1537371841160790849989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607816968430983299857 rfl
  have hBridge5 : (rup q11EdgeS002G017082F02AtanRatio) = N3.frac (38345250013) 1099511627776 := root129_rup_cert (38345250013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F02AtanUp = N3.frac (38345250013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38345250013 : Int) * 1099511627776 = (38345250013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082F02AtanRatio) = q11EdgeS002G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082F02AtanH0 : Rat := ((947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G017082F02AtanH1 : Rat := ((12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G017082F02AtanH2 : Rat := ((33185826289583355044279574834557843716234601417024642764001928317874317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G017082F02AtanH3 : Rat := ((62739551493735003260825812583195584408884328551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G017082F02AtanH4 : Rat := ((830309424498410990485415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F02AtanP1 : Rat := ((91897387405174125009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G017082F02AtanP2 : Rat := ((8445129811896655900842974542808759250081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G017082F02AtanP3 : Rat := ((776085366010852273448248771148853491681924280719504187375729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G017082F02AtanP4 : Rat := ((71320217539785646678640120487293223024991273715735044937304680400395581498506561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G017082F02AtanP5 : Rat := ((6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G017082F02AtanP6 : Rat := ((602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G017082F02AtanH6_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 6 0 = q11EdgeS002G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082F02AtanH5_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 5 1 = q11EdgeS002G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-91897387405174125009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH6)) = q11EdgeS002G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 5 0 q11EdgeS002G017082F02AtanH6 q11EdgeS002G017082F02AtanH5 q11EdgeS002G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f4f2f975cced4e7 : q11EdgeS002G017082F02AtanH4 = N3.frac (830309424498410990485415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanH4_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 4 2 = q11EdgeS002G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH4 = N3.frac (830309424498410990485415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f4f2f975cced4e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-91897387405174125009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-91897387405174125009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH5) = N3.frac (-91897387405174125009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-91897387405174125009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830309424498410990485415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH5)) = N3.frac (830309424498410990485415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830309424498410990485415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830309424498410990485415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH5)) = q11EdgeS002G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 4 1 q11EdgeS002G017082F02AtanH5 q11EdgeS002G017082F02AtanH4 q11EdgeS002G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60c705b73410564f : q11EdgeS002G017082F02AtanH3 = N3.frac (62739551493735003260825812583195584408884328551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanH3_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 3 3 = q11EdgeS002G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH3 = N3.frac (62739551493735003260825812583195584408884328551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60c705b73410564f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH4 = N3.frac (830309424498410990485415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f4f2f975cced4e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-91897387405174125009 : Int) * (830309424498410990485415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-8478140761033072248395724654600227422360415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH4) = N3.frac (-8478140761033072248395724654600227422360415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-8478140761033072248395724654600227422360415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62739551493735003260825812583195584408884328551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH4)) = N3.frac (62739551493735003260825812583195584408884328551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62739551493735003260825812583195584408884328551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62739551493735003260825812583195584408884328551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH4)) = q11EdgeS002G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 3 2 q11EdgeS002G017082F02AtanH4 q11EdgeS002G017082F02AtanH3 q11EdgeS002G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6cefcb0a5af36393 : q11EdgeS002G017082F02AtanH2 = N3.frac (33185826289583355044279574834557843716234601417024642764001928317874317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanH2_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 2 4 = q11EdgeS002G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH2 = N3.frac (33185826289583355044279574834557843716234601417024642764001928317874317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6cefcb0a5af36393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH3 = N3.frac (62739551493735003260825812583195584408884328551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60c705b73410564f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-91897387405174125009 : Int) * (62739551493735003260825812583195584408884328551 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5765600869246636550037550530068254737272102309068506543543901831959 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH3) = N3.frac (-5765600869246636550037550530068254737272102309068506543543901831959) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5765600869246636550037550530068254737272102309068506543543901831959 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33185826289583355044279574834557843716234601417024642764001928317874317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH3)) = N3.frac (33185826289583355044279574834557843716234601417024642764001928317874317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33185826289583355044279574834557843716234601417024642764001928317874317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33185826289583355044279574834557843716234601417024642764001928317874317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH3)) = q11EdgeS002G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 2 3 q11EdgeS002G017082F02AtanH3 q11EdgeS002G017082F02AtanH2 q11EdgeS002G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44502534b3864703 : q11EdgeS002G017082F02AtanH1 = N3.frac (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanH1_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 1 5 = q11EdgeS002G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH1 = N3.frac (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44502534b3864703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH2 = N3.frac (33185826289583355044279574834557843716234601417024642764001928317874317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6cefcb0a5af36393
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-91897387405174125009 : Int) * (33185826289583355044279574834557843716234601417024642764001928317874317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-3049690734894653776845167156003386322238839612334185501933066023469239716093144605308493853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH2) = N3.frac (-3049690734894653776845167156003386322238839612334185501933066023469239716093144605308493853) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-3049690734894653776845167156003386322238839612334185501933066023469239716093144605308493853 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH2)) = N3.frac (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH2)) = q11EdgeS002G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 1 4 q11EdgeS002G017082F02AtanH2 q11EdgeS002G017082F02AtanH1 q11EdgeS002G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af121302ca62b428 : q11EdgeS002G017082F02AtanH0 = N3.frac (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanH0_exact : hsum (-q11EdgeS002G017082F02AtanDown ^ 2) 0 6 = q11EdgeS002G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge8 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (-91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F02AtanH0 = N3.frac (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af121302ca62b428
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F02AtanH1 = N3.frac (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44502534b3864703
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-91897387405174125009 : Int) * (12538992542015750330083089939133759313110328786145164747412825969952581087393874676273802354601 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-384100218434736833294877255793466806905775351753301590392808641837842324905548163286989421682573443040621373438803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH1) = N3.frac (-384100218434736833294877255793466806905775351753301590392808641837842324905548163286989421682573443040621373438803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-384100218434736833294877255793466806905775351753301590392808641837842324905548163286989421682573443040621373438803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH1)) = N3.frac (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F02AtanDown ^ 2)) * q11EdgeS002G017082F02AtanH1)) = q11EdgeS002G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F02AtanDown ^ 2) 0 5 q11EdgeS002G017082F02AtanH1 q11EdgeS002G017082F02AtanH0 q11EdgeS002G017082F02AtanH1_exact hBridge33
theorem q11EdgeS002G017082F02AtanP0_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5600c6cbc7ba719 : q11EdgeS002G017082F02AtanP1 = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP1_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP1 = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e5600c6cbc7ba719
  have hBridge2 : q11EdgeS002G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP0 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91897387405174125009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (91897387405174125009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP0 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 0 q11EdgeS002G017082F02AtanP0 q11EdgeS002G017082F02AtanP1 q11EdgeS002G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd6c1280ceb10a62 : q11EdgeS002G017082F02AtanP2 = N3.frac (8445129811896655900842974542808759250081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP2_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP2 = N3.frac (8445129811896655900842974542808759250081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd6c1280ceb10a62
  have hBridge2 : q11EdgeS002G017082F02AtanP1 = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e5600c6cbc7ba719
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91897387405174125009 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (8445129811896655900842974542808759250081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP1 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (8445129811896655900842974542808759250081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8445129811896655900842974542808759250081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (8445129811896655900842974542808759250081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP1 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 1 q11EdgeS002G017082F02AtanP1 q11EdgeS002G017082F02AtanP2 q11EdgeS002G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61a8ea35807c4dd4 : q11EdgeS002G017082F02AtanP3 = N3.frac (776085366010852273448248771148853491681924280719504187375729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP3_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP3 = N3.frac (776085366010852273448248771148853491681924280719504187375729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61a8ea35807c4dd4
  have hBridge2 : q11EdgeS002G017082F02AtanP2 = N3.frac (8445129811896655900842974542808759250081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd6c1280ceb10a62
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8445129811896655900842974542808759250081 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (776085366010852273448248771148853491681924280719504187375729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP2 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (776085366010852273448248771148853491681924280719504187375729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776085366010852273448248771148853491681924280719504187375729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (776085366010852273448248771148853491681924280719504187375729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP2 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 2 q11EdgeS002G017082F02AtanP2 q11EdgeS002G017082F02AtanP3 q11EdgeS002G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_329ad08fcac8b6ae : q11EdgeS002G017082F02AtanP4 = N3.frac (71320217539785646678640120487293223024991273715735044937304680400395581498506561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP4_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP4 = N3.frac (71320217539785646678640120487293223024991273715735044937304680400395581498506561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_329ad08fcac8b6ae
  have hBridge2 : q11EdgeS002G017082F02AtanP3 = N3.frac (776085366010852273448248771148853491681924280719504187375729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_61a8ea35807c4dd4
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776085366010852273448248771148853491681924280719504187375729 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (71320217539785646678640120487293223024991273715735044937304680400395581498506561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP3 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (71320217539785646678640120487293223024991273715735044937304680400395581498506561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71320217539785646678640120487293223024991273715735044937304680400395581498506561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (71320217539785646678640120487293223024991273715735044937304680400395581498506561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP3 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 3 q11EdgeS002G017082F02AtanP3 q11EdgeS002G017082F02AtanP4 q11EdgeS002G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f01fe88f07b6dd9 : q11EdgeS002G017082F02AtanP5 = N3.frac (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP5_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP5 = N3.frac (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f01fe88f07b6dd9
  have hBridge2 : q11EdgeS002G017082F02AtanP4 = N3.frac (71320217539785646678640120487293223024991273715735044937304680400395581498506561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_329ad08fcac8b6ae
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71320217539785646678640120487293223024991273715735044937304680400395581498506561 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP4 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP4 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 4 q11EdgeS002G017082F02AtanP4 q11EdgeS002G017082F02AtanP5 q11EdgeS002G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_439ab887309c565a : q11EdgeS002G017082F02AtanP6 = N3.frac (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanP6_exact : (q11EdgeS002G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G017082F02AtanP6 = N3.frac (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_439ab887309c565a
  have hBridge2 : q11EdgeS002G017082F02AtanP5 = N3.frac (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f01fe88f07b6dd9
  have hBridge3 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9586312503 : Int) * (9586312503 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91897387405174125009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F02AtanDown ^ 2) = (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanDown) := pow_two q11EdgeS002G017082F02AtanDown
  have hBridge10 : (q11EdgeS002G017082F02AtanDown ^ 2) = N3.frac (91897387405174125009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6554141661074976207006439824582651727246300094244162881699245979416186850128968869383251893420684049 : Int) * (91897387405174125009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F02AtanP5 * (q11EdgeS002G017082F02AtanDown ^ 2)) = N3.frac (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F02AtanP5 * (q11EdgeS002G017082F02AtanDown ^ 2)) = q11EdgeS002G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F02AtanDown ^ 2) 5 q11EdgeS002G017082F02AtanP5 q11EdgeS002G017082F02AtanP6 q11EdgeS002G017082F02AtanP5_exact hBridge19
def q11EdgeS002G017082F02AtanSeries : QI := ⟨((8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Rat) / (5005 * 2 ^ 494)), ((8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G017082F02AtanShifted : QI := ⟨((8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Rat) / (5005 * 2 ^ 494)), ((8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G017082F02AtanPositive : QI := ⟨((7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G017082F02AtanValue : QI := ⟨((1688779110657 : Rat) / 1099511627776), ((1688779110659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_354a281a46e77d4c : q11EdgeS002G017082F02AtanSeries.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79e7d681fbb99712 : q11EdgeS002G017082F02AtanSeries.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanSeries_exact : atser q11EdgeS002G017082F02AtanRatio = q11EdgeS002G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082F02AtanRatio q11EdgeS002G017082F02AtanDown q11EdgeS002G017082F02AtanUp q11EdgeS002G017082F02AtanH0 q11EdgeS002G017082F02AtanP6 q11EdgeS002G017082F02AtanSeries
    q11EdgeS002G017082F02AtanDown_exact q11EdgeS002G017082F02AtanUp_exact q11EdgeS002G017082F02AtanH0_exact q11EdgeS002G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02AtanDown = N3.frac (9586312503) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G017082F02AtanUp = N3.frac (38345250013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082F02AtanH0 = N3.frac (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af121302ca62b428
  have hBridge7 : q11EdgeS002G017082F02AtanP6 = N3.frac (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_439ab887309c565a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9586312503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9586312503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9586312503 : Int) * (947726673882307419212169525153912240377825450843821508857113001397824837801746082173868792336485709163868864643318957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (9085204063264567163283283128738521909298689563375738030657267605783824719622825502774623823856763536838417772982663152906019371 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) = N3.frac (9085204063264567163283283128738521909298689563375738030657267605783824719622825502774623823856763536838417772982663152906019371) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9586312503 : Int) * (602308495336198537222150231071211970418459046266894474548563758176771325835627583752921931023922451251448146495818281441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) = N3.frac (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat)) = N3.frac (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((9085204063264567163283283128738521909298689563375738030657267605783824719622825502774623823856763536838417772982663152906019371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) - ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat))) = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((9085204063264567163283283128738521909298689563375738030657267605783824719622825502774623823856763536838417772982663152906019371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5773917459504517225863009648662298395385740097221785976346512035702651445029963628982315170157531386534165363609038428593831156823 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8923961936945474371655784323000458126296839004483216549690741279493067591949467098770891236619014559248795719537171232235528396595054532558611180461783 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) + ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat))) = N3.frac (8923961936945474371655784323000458126296839004483216549690741279493067591949467098770891236619014559248795719537171232235528396595054532558611180461783) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38345250013 : Int) * 274877906944 - (9586312503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G017082F02AtanUp - q11EdgeS002G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((8923961936945474371655784323000458126296839004483216549690741279493067591949467098770891236619014559248795719537171232235528396595054532558611180461783 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) + ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F02AtanUp - q11EdgeS002G017082F02AtanDown)) = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082F02AtanSeries.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_354a281a46e77d4c
  have hBridge52 : q11EdgeS002G017082F02AtanSeries.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79e7d681fbb99712
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) - ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat))) = q11EdgeS002G017082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanH0) + ((q11EdgeS002G017082F02AtanDown * q11EdgeS002G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F02AtanUp - q11EdgeS002G017082F02AtanDown)) = q11EdgeS002G017082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8ca0597a43f5bc6 : q11EdgeS002G017082F02AtanShifted.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fc0d69bce5019bb : q11EdgeS002G017082F02AtanShifted.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanShifted_exact : atanS q11EdgeS002G017082F02AtanReduced = q11EdgeS002G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082F02AtanReduced q11EdgeS002G017082F02AtanRatio q11EdgeS002G017082F02AtanIndex q11EdgeS002G017082F02AtanSeries q11EdgeS002G017082F02AtanShifted
    q11EdgeS002G017082F02AtanIndex_exact q11EdgeS002G017082F02AtanRatio_exact q11EdgeS002G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02AtanSeries.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_354a281a46e77d4c
  have hBridge5 : q11EdgeS002G017082F02AtanSeries.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79e7d681fbb99712
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082F02AtanSeries.lo) = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082F02AtanSeries.hi) = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082F02AtanShifted.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8ca0597a43f5bc6
  have hBridge17 : q11EdgeS002G017082F02AtanShifted.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fc0d69bce5019bb
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082F02AtanSeries.lo) = q11EdgeS002G017082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082F02AtanSeries.hi) = q11EdgeS002G017082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_82195bebfbfbedc2 : q11EdgeS002G017082F02AtanPositive.lo = N3.frac (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ecc9cfe24424298 : q11EdgeS002G017082F02AtanPositive.hi = N3.frac (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F02AtanPositive_exact : atanP q11EdgeS002G017082F02AtanMagnitude = q11EdgeS002G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082F02AtanMagnitude q11EdgeS002G017082F02AtanReduced q11EdgeS002G017082F02AtanShifted q11EdgeS002G017082F02AtanPositive
    q11EdgeS002G017082F02AtanReduced_exact q11EdgeS002G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02AtanMagnitude = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (1537371841160790849989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483756303023290849988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082F02AtanShifted.lo = N3.frac (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8ca0597a43f5bc6
  have hBridge24 : q11EdgeS002G017082F02AtanShifted.hi = N3.frac (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fc0d69bce5019bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8923961937178295351822153122181217528439524616927374950346103000562434532551009475539374859418860076613428464857594683156447578710724336152289027071703 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F02AtanShifted.hi) = N3.frac (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8923961936945474367209867879181979862382321575013246785243721404632292390162652831279849623945942564932413038515872064604221066616094942541361189708073 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F02AtanShifted.lo) = N3.frac (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082F02AtanPositive.lo = N3.frac (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82195bebfbfbedc2
  have hBridge46 : q11EdgeS002G017082F02AtanPositive.hi = N3.frac (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ecc9cfe24424298
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F02AtanShifted.hi) = q11EdgeS002G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F02AtanShifted.lo) = q11EdgeS002G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082F02AtanValue_exact : atanI q11EdgeS002G017082F02AtanArgument = q11EdgeS002G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082F02AtanArgument q11EdgeS002G017082F02AtanMagnitude q11EdgeS002G017082F02AtanPositive q11EdgeS002G017082F02AtanValue
    q11EdgeS002G017082F02AtanMagnitude_exact q11EdgeS002G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02AtanArgument = N3.frac (1537371841160790849989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (1537371841160790849989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537371841160790849989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F02AtanPositive.lo = N3.frac (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82195bebfbfbedc2
  have hBridge10 : q11EdgeS002G017082F02AtanPositive.hi = N3.frac (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ecc9cfe24424298
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1688779110657 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2297448442681808886977916783818218690499187185586485048918881714133327744614922319111717112085048050447840294670611760286894883002001497070817678125709442032894738432 rfl
  have hInt13 : (7499374538951127766803904575780948111511374909346934742645371885379228633347406488927714677584621976174825875766428192675252038547063659841726860741537429009372962757 : Int) * 1099511627776 < ((1688779110657 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2585161399296797712417362633405155484585729596925446391721768468030730240632867346107699152237694860694326514786463285835516716458885336666051800274290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G017082F02AtanPositive.lo) = N3.frac (1688779110657) 1099511627776 := root129_rdn_cert (1688779110657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1688779110659 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2297448562761865982591089458413997299385351447296141667785097616112108901919622908324540949888306118069776876869369837176590578049775296551579050358469607343075098623 rfl
  have hInt17 : (7499374538955568474695220648577099797501690903027177898408155737402638474846041957327005526353957037928676699808487971580179839454064103767615710070393033527178403899 : Int) * 1099511627776 ≤ (1688779110659 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2585161279216740616804189958809376875699565335215789772855552566051949083328166756894875314434436793072389932587705208945821021411111537185290428041530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G017082F02AtanPositive.hi) = N3.frac (1688779110659) 1099511627776 := root129_rup_cert (1688779110659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082F02AtanValue.lo = N3.frac (1688779110657) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082F02AtanValue.hi = N3.frac (1688779110659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688779110657 : Int) * 1099511627776 = (1688779110657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082F02AtanPositive.lo) = q11EdgeS002G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688779110659 : Int) * 1099511627776 = (1688779110659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082F02AtanPositive.hi) = q11EdgeS002G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082F02 : EV := ⟨⟨((107881776811 : Rat) / 34359738368), ((107881776815 : Rat) / 34359738368)⟩, ⟨((873141659127 : Rat) / 549755813888), ((218285414785 : Rat) / 137438953472)⟩, ⟨((1688779110657 : Rat) / 1099511627776), ((1688779110659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082F02AtU_exact : edge q11EdgeS002G017082F02U q11EdgeS002G017082Y = q11EdgeS002G017082F02 := by
  refine q11Edge082_exact q11EdgeS002G017082F02U q11EdgeS002G017082Y q11EdgeS002G017082F02LogArgument q11EdgeS002G017082F02AtanArgument q11EdgeS002G017082F02LogValue q11EdgeS002G017082F02AtanValue q11EdgeS002G017082F02
    q11EdgeS002G017082F02LogArgument_exact q11EdgeS002G017082F02AtanArgument_exact q11EdgeS002G017082F02LogValue_exact q11EdgeS002G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F02U = N3.frac (1537371841160790849989) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (1537371841160790849989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537371841160790849989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082F02LogValue.lo = N3.frac (873141659127) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G017082F02LogValue.hi = N3.frac (218285414785) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873141659127 : Int) * (549755813888 : Int) = (873141659127 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) = N3.frac (873141659127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218285414785 : Int) * (137438953472 : Int) = (218285414785 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) = N3.frac (218285414785) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082F02AtanValue.lo = N3.frac (1688779110657) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082F02AtanValue.hi = N3.frac (1688779110659) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873141659127 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323385845239 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (323385845239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1537371841160790849989 : Int) * (323385845239 : Int) * (172763031844284463532830883840000 : Int) = (497164292300419999929390018852371 : Int) * 314254124249208805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (497164292300419999929390018852371) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1688779110657 : Int) * (2159537898053555794160386048 : Int) = (565905005082773226133359375 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.lo) = N3.frac (565905005082773226133359375) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((497164292300419999929390018852371 : Int) * 2159537898053555794160386048 + (565905005082773226133359375 : Int) * 172763031844284463532830883840000) * (172763031844284463532830883840000 : Int) = (542436692707041858020058768852371 : Int) * 172763031844284463532830883840000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.lo)) = N3.frac (542436692707041858020058768852371) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218285414785 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (80846461313 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (80846461313) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1537371841160790849989 : Int) * (80846461313 : Int) * (43190757961071115883207720960000 : Int) = (124291073080101458466120074975557 : Int) * 314254124249208805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (124291073080101458466120074975557) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1688779110659 : Int) * (2159537898053555794160386048 : Int) = (565905005083443420360078125 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.hi) = N3.frac (565905005083443420360078125) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((124291073080101458466120074975557 : Int) * 2159537898053555794160386048 + (565905005083443420360078125 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (135609173181770326873321637475557 : Int) * 43190757961071115883207720960000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.hi)) = N3.frac (135609173181770326873321637475557) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172763031844284463532830883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3452216857952 : Int) * 172763031844284463532830883840000 ≤ (542436692707041858020058768852371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12470782402937994141073351376896 rfl
  have hInt80 : (542436692707041858020058768852371 : Int) * 1099511627776 < ((3452216857952 : Int)+1) * 172763031844284463532830883840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160292249441346469391757532463103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.lo))) = N3.frac (3452216857952) 1099511627776 := root129_rdn_cert (3452216857952 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3452216858080 : Int)-1) * 43190757961071115883207720960000 < (135609173181770326873321637475557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26293362055598600106086846431231 rfl
  have hInt84 : (135609173181770326873321637475557 : Int) * 1099511627776 ≤ (3452216858080 : Int) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16897395905472515777120874528768 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.hi))) = N3.frac (3452216858080) 1099511627776 := root129_rup_cert (3452216858080 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082F02.g.lo = N3.frac (107881776811) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3452216857952 : Int) * 34359738368 = (107881776811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.lo))) = q11EdgeS002G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082F02.g.hi = N3.frac (107881776815) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3452216858080 : Int) * 34359738368 = (107881776815 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F02AtanValue.hi))) = q11EdgeS002G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082F02.l.lo = N3.frac (873141659127) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873141659127 : Int) * 549755813888 = (873141659127 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.lo) = q11EdgeS002G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082F02.l.hi = N3.frac (218285414785) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218285414785 : Int) * 137438953472 = (218285414785 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F02LogValue.hi) = q11EdgeS002G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082F02.a.lo = N3.frac (1688779110657) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688779110657 : Int) * 1099511627776 = (1688779110657 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082F02AtanValue.lo = q11EdgeS002G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082F02.a.hi = N3.frac (1688779110659) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688779110659 : Int) * 1099511627776 = (1688779110659 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082F02AtanValue.hi = q11EdgeS002G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082F02_exact : edge (q11EdgeS002G017082X + frequencyEdge 2) q11EdgeS002G017082Y = q11EdgeS002G017082F02 := by
  rw [q11EdgeS002G017082F02U_exact]
  exact q11EdgeS002G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
