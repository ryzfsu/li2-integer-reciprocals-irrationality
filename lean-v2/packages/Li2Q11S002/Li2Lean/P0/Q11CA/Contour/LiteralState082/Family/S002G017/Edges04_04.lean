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
def q11EdgeS002G017082P04U : Rat := ((516045937350862233739 : Rat) / 314254124249208805000)
def q11EdgeS002G017082P04LogArgument : Rat := ((269178035386103746427521093950320669920121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082P04AtanArgument : Rat := ((516045937350862233739 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082P04U_exact : q11EdgeS002G017082X - pinnedEdge 4 = q11EdgeS002G017082P04U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (24 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (516045937350862233739 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 4) = N3.frac (516045937350862233739) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P04U = N3.frac (516045937350862233739) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (516045937350862233739 : Int) * 314254124249208805000 = (516045937350862233739 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 4) = q11EdgeS002G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P04LogArgument_exact : q11EdgeS002G017082P04U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P04LogArgument := by
  have hBridge1 : q11EdgeS002G017082P04U = N3.frac (516045937350862233739) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516045937350862233739 : Int) * (516045937350862233739 : Int) * (98755654607637165478828668489528025000000 : Int) = (266303409456330029458614843950320669920121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082P04U * q11EdgeS002G017082P04U) = N3.frac (266303409456330029458614843950320669920121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04U ^ 2) = (q11EdgeS002G017082P04U * q11EdgeS002G017082P04U) := pow_two q11EdgeS002G017082P04U
  have hBridge8 : (q11EdgeS002G017082P04U ^ 2) = N3.frac (266303409456330029458614843950320669920121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((266303409456330029458614843950320669920121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P04U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P04LogArgument = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 = (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P04U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P04AtanArgument_exact : q11EdgeS002G017082P04U / q11EdgeS002G017082Y = q11EdgeS002G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P04U = N3.frac (516045937350862233739) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (516045937350862233739 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (516045937350862233739 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P04U / q11EdgeS002G017082Y) = N3.frac (516045937350862233739) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P04AtanArgument = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516045937350862233739 : Int) * 53615538137500000000 = (516045937350862233739 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P04U / q11EdgeS002G017082Y) = q11EdgeS002G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P04LogK : Int := 2
def q11EdgeS002G017082P04LogDown : Rat := ((187308502121 : Rat) / 274877906944)
def q11EdgeS002G017082P04LogUp : Rat := ((749234008485 : Rat) / 1099511627776)
def q11EdgeS002G017082P04LogY : Rat := ((-87569404823 : Rat) / 462186409065)
theorem q11EdgeS002G017082P04LogK_exact : logRed q11EdgeS002G017082P04LogArgument = q11EdgeS002G017082P04LogK := by
  have hBridge1 : q11EdgeS002G017082P04LogArgument = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25772595337438818639599131767008083326281 : Int) * 269178035386103746427521093950320669920121 + (-70248297247338998230794828602054981254410 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P04LogArgument.num = (269178035386103746427521093950320669920121 : Int) ∧ q11EdgeS002G017082P04LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (25772595337438818639599131767008083326281) (-70248297247338998230794828602054981254410) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 269178035386103746427521093950320669920121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (269178035386103746427521093950320669920121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 269178035386103746427521093950320669920121 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (269178035386103746427521093950320669920121 : Int) * 1 * (197511309215274330957657336979056050000000 : Int) = (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (269178035386103746427521093950320669920121) (197511309215274330957657336979056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197511309215274330957657336979056050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197511309215274330957657336979056049999999 rfl
  have hInt41 : (4 : Int) * 197511309215274330957657336979056050000000 < (269178035386103746427521093950320669920121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17488869297213915451933933934737809760362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 269178035386103746427521093950320669920121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G017082P04LogDown_exact : rdn (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK) = q11EdgeS002G017082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogArgument = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269178035386103746427521093950320669920121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK) = N3.frac (269178035386103746427521093950320669920121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749234008484 : Int) * 395022618430548661915314673958112100000000 ≤ (269178035386103746427521093950320669920121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355067958701940696031450869027984204880896 rfl
  have hInt18 : (269178035386103746427521093950320669920121 : Int) * 1099511627776 < ((749234008484 : Int)+1) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39954659728607965883863804930127895119103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK)) = N3.frac (749234008484) 1099511627776 := root129_rdn_cert (749234008484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P04LogDown = N3.frac (187308502121) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749234008484 : Int) * 274877906944 = (187308502121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK)) = q11EdgeS002G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P04LogUp_exact : rup (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK) = q11EdgeS002G017082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogArgument = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269178035386103746427521093950320669920121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (269178035386103746427521093950320669920121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK) = N3.frac (269178035386103746427521093950320669920121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395022618430548661915314673958112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749234008485 : Int)-1) * 395022618430548661915314673958112100000000 < (269178035386103746427521093950320669920121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355067958701940696031450869027984204880895 rfl
  have hInt18 : (269178035386103746427521093950320669920121 : Int) * 1099511627776 ≤ (749234008485 : Int) * 395022618430548661915314673958112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39954659728607965883863804930127895119104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK)) = N3.frac (749234008485) 1099511627776 := root129_rup_cert (749234008485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P04LogUp = N3.frac (749234008485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749234008485 : Int) * 1099511627776 = (749234008485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P04LogArgument / pow2z q11EdgeS002G017082P04LogK)) = q11EdgeS002G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P04LogY_exact : logCoordinate q11EdgeS002G017082P04LogDown = q11EdgeS002G017082P04LogY := by
  have hBridge1 : q11EdgeS002G017082P04LogDown = N3.frac (187308502121) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187308502121 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-87569404823 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P04LogDown - (1 : Rat)) = N3.frac (-87569404823) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((187308502121 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (462186409065 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P04LogDown + (1 : Rat)) = N3.frac (462186409065) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-87569404823 : Int) * 274877906944 * (462186409065 : Int) = (-87569404823 : Int) * 274877906944 * (462186409065 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P04LogDown - (1 : Rat)) / (q11EdgeS002G017082P04LogDown + (1 : Rat))) = N3.frac (-87569404823) (462186409065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P04LogDown = ((q11EdgeS002G017082P04LogDown - (1 : Rat)) / (q11EdgeS002G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P04LogDown = N3.frac (-87569404823) (462186409065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt23 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-87569404823 : Int) * 462186409065 = (-87569404823 : Int) * 462186409065 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P04LogDown = q11EdgeS002G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P04LogH0 : Rat := ((428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228 : Rat) / 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125)
def q11EdgeS002G017082P04LogH1 : Rat := ((674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207 : Rat) / 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125)
def q11EdgeS002G017082P04LogH2 : Rat := ((1902156417721847516577011103398175423338566014275742151840691930563808 : Rat) / 9266350636250741077058672419948879132645540774548421535580693982078125)
def q11EdgeS002G017082P04LogH3 : Rat := ((6375030809224450960983447223366503960334378727 : Rat) / 43378485845467070144921124865680208822733148125)
def q11EdgeS002G017082P04LogH4 : Rat := ((29861662344665243911956 : Rat) / 261086560440932739546275)
def q11EdgeS002G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P04LogP1 : Rat := ((7668400661054455661329 : Rat) / 213616276724399514174225)
def q11EdgeS002G017082P04LogP2 : Rat := ((58804368698460412579663956895988778746046241 : Rat) / 45631913681595229632968975508053206683654350625)
def q11EdgeS002G017082P04LogP3 : Rat := ((450935459800163768294736810970227650854119764634944308397669514289 : Rat) / 9747719500471558795347434623582587139536218217382105771195275487640625)
def q11EdgeS002G017082P04LogP4 : Rat := ((3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081 : Rat) / 2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625)
def q11EdgeS002G017082P04LogP5 : Rat := ((26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649 : Rat) / 444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625)
def q11EdgeS002G017082P04LogP6 : Rat := ((203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521 : Rat) / 95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625)
theorem q11EdgeS002G017082P04LogH6_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 6 0 = q11EdgeS002G017082P04LogH6 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P04LogH5_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 5 1 = q11EdgeS002G017082P04LogH5 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213616276724399514174225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH6)) = q11EdgeS002G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 5 0 q11EdgeS002G017082P04LogH6 q11EdgeS002G017082P04LogH5 q11EdgeS002G017082P04LogH6_exact hBridge32
theorem q11EdgeS002G017082P04LogH4_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 4 2 = q11EdgeS002G017082P04LogH4 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH4 = N3.frac (29861662344665243911956) (261086560440932739546275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2349779043968394655916475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (1 : Int) * (2349779043968394655916475 : Int) = (7668400661054455661329 : Int) * 213616276724399514174225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH5) = N3.frac (7668400661054455661329) (2349779043968394655916475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2349779043968394655916475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261086560440932739546275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2349779043968394655916475 + (7668400661054455661329 : Int) * 9) * (261086560440932739546275 : Int) = (29861662344665243911956 : Int) * 9 * 2349779043968394655916475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH5)) = N3.frac (29861662344665243911956) (261086560440932739546275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261086560440932739546275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261086560440932739546275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29861662344665243911956 : Int) * 261086560440932739546275 = (29861662344665243911956 : Int) * 261086560440932739546275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH5)) = q11EdgeS002G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 4 1 q11EdgeS002G017082P04LogH5 q11EdgeS002G017082P04LogH4 q11EdgeS002G017082P04LogH5_exact hBridge32
theorem q11EdgeS002G017082P04LogH3_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 3 3 = q11EdgeS002G017082P04LogH3 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH3 = N3.frac (6375030809224450960983447223366503960334378727) (43378485845467070144921124865680208822733148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH4 = N3.frac (29861662344665243911956) (261086560440932739546275) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261086560440932739546275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6196926549352438592131589266525744117533306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (29861662344665243911956 : Int) * (6196926549352438592131589266525744117533306875 : Int) = (25443465696001766978836850977251406114438836 : Int) * 213616276724399514174225 * 261086560440932739546275 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH4) = N3.frac (25443465696001766978836850977251406114438836) (6196926549352438592131589266525744117533306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6196926549352438592131589266525744117533306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43378485845467070144921124865680208822733148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6196926549352438592131589266525744117533306875 + (25443465696001766978836850977251406114438836 : Int) * 7) * (43378485845467070144921124865680208822733148125 : Int) = (6375030809224450960983447223366503960334378727 : Int) * 7 * 6196926549352438592131589266525744117533306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH4)) = N3.frac (6375030809224450960983447223366503960334378727) (43378485845467070144921124865680208822733148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43378485845467070144921124865680208822733148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43378485845467070144921124865680208822733148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6375030809224450960983447223366503960334378727 : Int) * 43378485845467070144921124865680208822733148125 = (6375030809224450960983447223366503960334378727 : Int) * 43378485845467070144921124865680208822733148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH4)) = q11EdgeS002G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 3 2 q11EdgeS002G017082P04LogH4 q11EdgeS002G017082P04LogH3 q11EdgeS002G017082P04LogH4_exact hBridge32
theorem q11EdgeS002G017082P04LogH2_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 2 4 = q11EdgeS002G017082P04LogH2 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH2 = N3.frac (1902156417721847516577011103398175423338566014275742151840691930563808) (9266350636250741077058672419948879132645540774548421535580693982078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH3 = N3.frac (6375030809224450960983447223366503960334378727) (43378485845467070144921124865680208822733148125) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43378485845467070144921124865680208822733148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (6375030809224450960983447223366503960334378727 : Int) * (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) = (48886290471699301165276619408399596809457859366057844724553134148183 : Int) * 213616276724399514174225 * 43378485845467070144921124865680208822733148125 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH3) = N3.frac (48886290471699301165276619408399596809457859366057844724553134148183) (9266350636250741077058672419948879132645540774548421535580693982078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9266350636250741077058672419948879132645540774548421535580693982078125 + (48886290471699301165276619408399596809457859366057844724553134148183 : Int) * 5) * (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) = (1902156417721847516577011103398175423338566014275742151840691930563808 : Int) * 5 * 9266350636250741077058672419948879132645540774548421535580693982078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH3)) = N3.frac (1902156417721847516577011103398175423338566014275742151840691930563808) (9266350636250741077058672419948879132645540774548421535580693982078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1902156417721847516577011103398175423338566014275742151840691930563808 : Int) * 9266350636250741077058672419948879132645540774548421535580693982078125 = (1902156417721847516577011103398175423338566014275742151840691930563808 : Int) * 9266350636250741077058672419948879132645540774548421535580693982078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH3)) = q11EdgeS002G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 2 3 q11EdgeS002G017082P04LogH3 q11EdgeS002G017082P04LogH2 q11EdgeS002G017082P04LogH3_exact hBridge32
theorem q11EdgeS002G017082P04LogH1_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 1 5 = q11EdgeS002G017082P04LogH1 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH1 = N3.frac (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207) (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH2 = N3.frac (1902156417721847516577011103398175423338566014275742151840691930563808) (9266350636250741077058672419948879132645540774548421535580693982078125) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9266350636250741077058672419948879132645540774548421535580693982078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (1902156417721847516577011103398175423338566014275742151840691930563808 : Int) * (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) = (14586497531087190795938605184789805192517138092554092706818633560873637783608893912472580832 : Int) * 213616276724399514174225 * 9266350636250741077058672419948879132645540774548421535580693982078125 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH2) = N3.frac (14586497531087190795938605184789805192517138092554092706818633560873637783608893912472580832) (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 + (14586497531087190795938605184789805192517138092554092706818633560873637783608893912472580832 : Int) * 3) * (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) = (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207 : Int) * 3 * 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH2)) = N3.frac (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207) (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207 : Int) * 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 = (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207 : Int) * 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH2)) = q11EdgeS002G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 1 4 q11EdgeS002G017082P04LogH2 q11EdgeS002G017082P04LogH1 q11EdgeS002G017082P04LogH2_exact hBridge32
theorem q11EdgeS002G017082P04LogH0_exact : hsum (q11EdgeS002G017082P04LogY ^ 2) 0 6 = q11EdgeS002G017082P04LogH0 := by
  have hBridge1 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt2 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge6 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge8 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P04LogH0 = N3.frac (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228) (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P04LogH1 = N3.frac (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207) (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125) := rfl
  have hInt19 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7668400661054455661329 : Int) * (674400938110638460859125336456560433638040337813872135488211572639082629116663850265409690207 : Int) * (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) = (5171576599623365013469852175121841778797636793130974882754516154581646799023375281890496654879554343680347199905103 : Int) * 213616276724399514174225 * 1979443321738653810189560193815311885336569599163954128344178817234626973999164869058811328125 := rfl
  have hBridge23 : ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH1) = N3.frac (5171576599623365013469852175121841778797636793130974882754516154581646799023375281890496654879554343680347199905103) (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 + (5171576599623365013469852175121841778797636793130974882754516154581646799023375281890496654879554343680347199905103 : Int) * 1) * (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) = (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228 : Int) * 1 * 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH1)) = N3.frac (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228) (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228 : Int) * 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 = (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228 : Int) * 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P04LogY ^ 2) * q11EdgeS002G017082P04LogH1)) = q11EdgeS002G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 0 5 q11EdgeS002G017082P04LogH1 q11EdgeS002G017082P04LogH0 q11EdgeS002G017082P04LogH1_exact hBridge32
theorem q11EdgeS002G017082P04LogP0_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P04LogP0 := by
  have hBridge1 : q11EdgeS002G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P04LogP1_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P04LogP1 := by
  have hBridge1 : q11EdgeS002G017082P04LogP1 = N3.frac (7668400661054455661329) (213616276724399514174225) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7668400661054455661329 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 1 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP0 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7668400661054455661329 : Int) * 213616276724399514174225 = (7668400661054455661329 : Int) * 213616276724399514174225 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP0 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 0 q11EdgeS002G017082P04LogP0 q11EdgeS002G017082P04LogP1 q11EdgeS002G017082P04LogP0_exact hBridge19
theorem q11EdgeS002G017082P04LogP2_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P04LogP2 := by
  have hBridge1 : q11EdgeS002G017082P04LogP2 = N3.frac (58804368698460412579663956895988778746046241) (45631913681595229632968975508053206683654350625) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP1 = N3.frac (7668400661054455661329) (213616276724399514174225) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45631913681595229632968975508053206683654350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7668400661054455661329 : Int) * (7668400661054455661329 : Int) * (45631913681595229632968975508053206683654350625 : Int) = (58804368698460412579663956895988778746046241 : Int) * 213616276724399514174225 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP1 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (58804368698460412579663956895988778746046241) (45631913681595229632968975508053206683654350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45631913681595229632968975508053206683654350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45631913681595229632968975508053206683654350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58804368698460412579663956895988778746046241 : Int) * 45631913681595229632968975508053206683654350625 = (58804368698460412579663956895988778746046241 : Int) * 45631913681595229632968975508053206683654350625 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP1 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 1 q11EdgeS002G017082P04LogP1 q11EdgeS002G017082P04LogP2 q11EdgeS002G017082P04LogP1_exact hBridge19
theorem q11EdgeS002G017082P04LogP3_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P04LogP3 := by
  have hBridge1 : q11EdgeS002G017082P04LogP3 = N3.frac (450935459800163768294736810970227650854119764634944308397669514289) (9747719500471558795347434623582587139536218217382105771195275487640625) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP2 = N3.frac (58804368698460412579663956895988778746046241) (45631913681595229632968975508053206683654350625) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (45631913681595229632968975508053206683654350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9747719500471558795347434623582587139536218217382105771195275487640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58804368698460412579663956895988778746046241 : Int) * (7668400661054455661329 : Int) * (9747719500471558795347434623582587139536218217382105771195275487640625 : Int) = (450935459800163768294736810970227650854119764634944308397669514289 : Int) * 45631913681595229632968975508053206683654350625 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP2 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (450935459800163768294736810970227650854119764634944308397669514289) (9747719500471558795347434623582587139536218217382105771195275487640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9747719500471558795347434623582587139536218217382105771195275487640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9747719500471558795347434623582587139536218217382105771195275487640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450935459800163768294736810970227650854119764634944308397669514289 : Int) * 9747719500471558795347434623582587139536218217382105771195275487640625 = (450935459800163768294736810970227650854119764634944308397669514289 : Int) * 9747719500471558795347434623582587139536218217382105771195275487640625 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP2 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 2 q11EdgeS002G017082P04LogP2 q11EdgeS002G017082P04LogP3 q11EdgeS002G017082P04LogP2_exact hBridge19
theorem q11EdgeS002G017082P04LogP4_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P04LogP4 := by
  have hBridge1 : q11EdgeS002G017082P04LogP4 = N3.frac (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081) (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP3 = N3.frac (450935459800163768294736810970227650854119764634944308397669514289) (9747719500471558795347434623582587139536218217382105771195275487640625) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (9747719500471558795347434623582587139536218217382105771195275487640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450935459800163768294736810970227650854119764634944308397669514289 : Int) * (7668400661054455661329 : Int) * (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 : Int) = (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081 : Int) * 9747719500471558795347434623582587139536218217382105771195275487640625 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP3 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081) (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081 : Int) * 2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 = (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081 : Int) * 2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP3 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 3 q11EdgeS002G017082P04LogP3 q11EdgeS002G017082P04LogP4 q11EdgeS002G017082P04LogP3_exact hBridge19
theorem q11EdgeS002G017082P04LogP5_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P04LogP5 := by
  have hBridge1 : q11EdgeS002G017082P04LogP5 = N3.frac (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649) (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP4 = N3.frac (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081) (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3457953778024470757379725216250120384761593426556714561702242472810196166751989710230081 : Int) * (7668400661054455661329 : Int) * (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 : Int) = (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649 : Int) * 2082271546244557904225381502584938476782625162756886810336084210337724479141978628490437890625 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP4 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649) (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649 : Int) * 444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 = (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649 : Int) * 444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP4 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 4 q11EdgeS002G017082P04LogP4 q11EdgeS002G017082P04LogP5 q11EdgeS002G017082P04LogP4_exact hBridge19
theorem q11EdgeS002G017082P04LogP6_exact : (q11EdgeS002G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P04LogP6 := by
  have hBridge1 : q11EdgeS002G017082P04LogP6 = N3.frac (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521) (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625) := rfl
  have hBridge2 : q11EdgeS002G017082P04LogP5 = N3.frac (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649) (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625) := rfl
  have hBridge3 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hInt4 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge8 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge10 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge9.trans hBridge8
  have hInt11 : (444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26516975037298603989893292098529125543662575202648821402988766546462962802499815650348251964080723137604237649 : Int) * (7668400661054455661329 : Int) * (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 : Int) = (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521 : Int) * 444807094837920741245360692371661938900203117361114911440225191976533588710874809992157346659978800664681697744140625 * 213616276724399514174225 := rfl
  have hBridge15 : (q11EdgeS002G017082P04LogP5 * (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521) (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521 : Int) * 95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 = (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521 : Int) * 95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 := rfl
  have hBridge19 : (q11EdgeS002G017082P04LogP5 * (q11EdgeS002G017082P04LogY ^ 2)) = q11EdgeS002G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04LogY ^ 2) 5 q11EdgeS002G017082P04LogP5 q11EdgeS002G017082P04LogP6 q11EdgeS002G017082P04LogP5_exact hBridge19
def q11EdgeS002G017082P04LogPositive : QI := ⟨((551253534265 : Rat) / 549755813888), ((1102507070383 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P04LogPositive_exact : logPos q11EdgeS002G017082P04LogArgument q11EdgeS002G017082P04LogK = q11EdgeS002G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P04LogArgument q11EdgeS002G017082P04LogK q11EdgeS002G017082P04LogDown q11EdgeS002G017082P04LogUp q11EdgeS002G017082P04LogY q11EdgeS002G017082P04LogH0 q11EdgeS002G017082P04LogP6 q11EdgeS002G017082P04LogPositive
    q11EdgeS002G017082P04LogDown_exact q11EdgeS002G017082P04LogUp_exact q11EdgeS002G017082P04LogY_exact q11EdgeS002G017082P04LogH0_exact q11EdgeS002G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04LogDown = N3.frac (187308502121) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G017082P04LogUp = N3.frac (749234008485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P04LogY = N3.frac (-87569404823) (462186409065) := rfl
  have hBridge7 : q11EdgeS002G017082P04LogH0 = N3.frac (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228) (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125) := rfl
  have hBridge8 : q11EdgeS002G017082P04LogP6 = N3.frac (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521) (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (187308502121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187308502120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (462186409065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462186409064 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-87569404823 : Int) * 1 < (0 : Int) * 462186409065 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87569404822 rfl
  have hBridge16 : q11EdgeS002G017082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082P04LogY) = N3.frac (87569404823) (462186409065) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-87569404823) (462186409065))
  have hInt18 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-87569404823 : Int) * (428012888976412217802269522701269610856768501445055026498771056675483947178496960089249949652637179666896282092483228 : Int) * (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) = (-37480833944237195598850187201582467049184036772637084106981874974010930309911748938730403051564153415791424818510269318069808644 : Int) * 462186409065 * 422841312376788852788799670526147769077970864651924051616016540520902300379473584807359452997757625323215934892578125 := rfl
  have hBridge22 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0) = N3.frac (-37480833944237195598850187201582467049184036772637084106981874974010930309911748938730403051564153415791424818510269318069808644) (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37480833944237195598850187201582467049184036772637084106981874974010930309911748938730403051564153415791424818510269318069808644 : Int) * (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) = (-74961667888474391197700374403164934098368073545274168213963749948021860619823497877460806103128306831582849637020538636139617288 : Int) * 1 * 195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) = N3.frac (-74961667888474391197700374403164934098368073545274168213963749948021860619823497877460806103128306831582849637020538636139617288) (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43916044605609766890539554033688364382733899253052325417795133172084808774963081709640751406468169735556375932741046300500100515269390540927310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87569404823 : Int) * (203342788905185113902575638369744940700140449804602643195037442522513434066153630830723534917191463855625468875991476618849175175521 : Int) * (43916044605609766890539554033688364382733899253052325417795133172084808774963081709640751406468169735556375932741046300500100515269390540927310791015625 : Int) = (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 462186409065 * 95018035459873495729831763208011812771009308114329948612495194579104599173363582751677404965858999139837409171094026489167033887129150390625 := rfl
  have hBridge32 : ((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) = N3.frac (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783) (43916044605609766890539554033688364382733899253052325417795133172084808774963081709640751406468169735556375932741046300500100515269390540927310791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (462186409065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-87569404823 : Int) * (-87569404823 : Int) * (213616276724399514174225 : Int) = (7668400661054455661329 : Int) * 462186409065 * 462186409065 := rfl
  have hBridge37 : (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) = N3.frac (7668400661054455661329) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082P04LogY ^ 2) = (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogY) := pow_two q11EdgeS002G017082P04LogY
  have hBridge39 : (q11EdgeS002G017082P04LogY ^ 2) = N3.frac (7668400661054455661329) (213616276724399514174225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 213616276724399514174225 - (7668400661054455661329 : Int) * 1) * (213616276724399514174225 : Int) = (205947876063345058512896 : Int) * 1 * 213616276724399514174225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2)) = N3.frac (205947876063345058512896) (213616276724399514174225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43916044605609766890539554033688364382733899253052325417795133172084808774963081709640751406468169735556375932741046300500100515269390540927310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213616276724399514174225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (42339545704643344931067018079282908304746838000527241107039893577698460726317435781188157712027348019464857090959348521557371952060812387942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205947876063345058512896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 213616276724399514174225 * (42339545704643344931067018079282908304746838000527241107039893577698460726317435781188157712027348019464857090959348521557371952060812387942400000000000 : Int) = (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 43916044605609766890539554033688364382733899253052325417795133172084808774963081709640751406468169735556375932741046300500100515269390540927310791015625 * (205947876063345058512896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))) = N3.frac (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783) (42339545704643344931067018079282908304746838000527241107039893577698460726317435781188157712027348019464857090959348521557371952060812387942400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42339545704643344931067018079282908304746838000527241107039893577698460726317435781188157712027348019464857090959348521557371952060812387942400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * (21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 : Int) = (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 1 * 42339545704643344931067018079282908304746838000527241107039893577698460726317435781188157712027348019464857090959348521557371952060812387942400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2)))) = N3.frac (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783) (21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G017082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749234008485 : Int) * 274877906944 - (187308502121 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749234008484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187308502121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (749234008484 : Int) = (1 : Int) * 1099511627776 * (187308502121 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) / q11EdgeS002G017082P04LogDown) = N3.frac (1) (749234008484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-74961667888474391197700374403164934098368073545274168213963749948021860619823497877460806103128306831582849637020538636139617288 : Int) * 21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 - (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125) * (326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000 : Int) = (-125049390205378719379981541076327568243113789930240932941461682239859507680449994858432881608642777411459059703622978598277920982607056023976329751264847 : Int) * 195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 * 21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) = N3.frac (-125049390205378719379981541076327568243113789930240932941461682239859507680449994858432881608642777411459059703622978598277920982607056023976329751264847) (326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-125049390205378719379981541076327568243113789930240932941461682239859507680449994858432881608642777411459059703622978598277920982607056023976329751264847 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000) * (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Int) = (15962044700078292655246564755711067079692801689603294457788426266617673064644428523891717626266229227181256076518930681705547787472075584055403696974442267714509 : Int) * 326014501925753755969216039210478393946550652604059756524207180548278147592644255515148814382610579749879399600386983615991764030868255387156480000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogK : Rat) * L2.lo)) = N3.frac (15962044700078292655246564755711067079692801689603294457788426266617673064644428523891717626266229227181256076518930681705547787472075584055403696974442267714509) (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-74961667888474391197700374403164934098368073545274168213963749948021860619823497877460806103128306831582849637020538636139617288 : Int) * 21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 + (17806606999475988203088011458777846467426728101896560110602059948896573199194926260726923015157115080573239109870884401533542693324840528937783 : Int) * 195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125) * (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) = (-625246948284676118980605522106084076563780593667488537015238154166580306272177701616145763891267742723099576109836070071273407076869705347856207299905653 : Int) * 195431507771759980126176230572135356577708199930165918559512395102999898786086882997136205365716246345358882925587520113720703125 * 21169772852321672465533509039641454152373419000263620553519946788849230363158717890594078856013674009732428545479674260778685976030406193971200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) = N3.frac (-625246948284676118980605522106084076563780593667488537015238154166580306272177701616145763891267742723099576109836070071273407076869705347856207299905653) (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749234008484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-625246948284676118980605522106084076563780593667488537015238154166580306272177701616145763891267742723099576109836070071273407076869705347856207299905653 : Int) * 749234008484 + (1 : Int) * 1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000) * (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) = (-625246948282500466926413458275450909012707633195286585933387963432838888080158654433458345835419116945180645843877514237435717885240649914742607299905653 : Int) * 1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 * 749234008484 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) / q11EdgeS002G017082P04LogDown)) = N3.frac (-625246948282500466926413458275450909012707633195286585933387963432838888080158654433458345835419116945180645843877514237435717885240649914742607299905653) (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-625246948282500466926413458275450909012707633195286585933387963432838888080158654433458345835419116945180645843877514237435717885240649914742607299905653 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000) * (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Int) = (15962044726879006815175806866311110729717737986947267726473835976505361032294168676862311802865069194635026982945331898028327875595107811021213844403419460623411 : Int) * 1630072509628768779846080196052391969732753263020298782621035902741390737963221277575744071913052898749396998001934918079958820154341276935782400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) / q11EdgeS002G017082P04LogDown)) + ((q11EdgeS002G017082P04LogK : Rat) * L2.hi)) = N3.frac (15962044726879006815175806866311110729717737986947267726473835976505361032294168676862311802865069194635026982945331898028327875595107811021213844403419460623411) (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102507068530 : Int) * 15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 ≤ (15962044700078292655246564755711067079692801689603294457788426266617673064644428523891717626266229227181256076518930681705547787472075584055403696974442267714509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14071471023926484377325469195702385524454190519664511952495120930761142518359719261299498576775511832047113253582686347627483112578895795897264044516561842601984 rfl
  have hInt115 : (15962044700078292655246564755711067079692801689603294457788426266617673064644428523891717626266229227181256076518930681705547787472075584055403696974442267714509 : Int) * 1099511627776 < ((1102507068530 : Int)+1) * 15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847205827916960738358907718871754804967228064518093346538432806947751407062363527526127125500395382302466805029959336747114740490843236678735955483438157398015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogK : Rat) * L2.lo))) = N3.frac (1102507068530) 1099511627776 := root129_rdn_cert (1102507068530 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102507070383 : Int)-1) * 15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 < (15962044726879006815175806866311110729717737986947267726473835976505361032294168676862311802865069194635026982945331898028327875595107811021213844403419460623411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378792952959516137719241139964666719365366649205735922441318145624617252787639330337637930217862210908225203689114607708147655506404163358518770562564343463935 rfl
  have hInt119 : (15962044726879006815175806866311110729717737986947267726473835976505361032294168676862311802865069194635026982945331898028327875595107811021213844403419460623411 : Int) * 1099511627776 ≤ (1102507070383 : Int) * 15918676851843445115684376914574140329421418584182605299033553737708893925422082788825625702275907214349580058612645684374597853069739032576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15539883898883928977965135774609473610056051934976869376592235592084276672634443458487987772058045003441354854923531076666450197563334869217481229437435656536064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) / q11EdgeS002G017082P04LogDown)) + ((q11EdgeS002G017082P04LogK : Rat) * L2.hi))) = N3.frac (1102507070383) 1099511627776 := root129_rup_cert (1102507070383 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082P04LogPositive.lo = N3.frac (551253534265) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G017082P04LogPositive.hi = N3.frac (1102507070383) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102507068530 : Int) * 549755813888 = (551253534265 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogK : Rat) * L2.lo))) = q11EdgeS002G017082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102507070383 : Int) * 1099511627776 = (1102507070383 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082P04LogY * q11EdgeS002G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082P04LogY) * q11EdgeS002G017082P04LogP6) / ((1 : Rat) - (q11EdgeS002G017082P04LogY ^ 2))))) + ((q11EdgeS002G017082P04LogUp - q11EdgeS002G017082P04LogDown) / q11EdgeS002G017082P04LogDown)) + ((q11EdgeS002G017082P04LogK : Rat) * L2.hi))) = q11EdgeS002G017082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082P04LogValue : QI := ⟨((551253534265 : Rat) / 549755813888), ((1102507070383 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P04LogValue_exact : logI q11EdgeS002G017082P04LogArgument = q11EdgeS002G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P04LogArgument q11EdgeS002G017082P04LogK q11EdgeS002G017082P04LogPositive q11EdgeS002G017082P04LogValue q11EdgeS002G017082P04LogK_exact q11EdgeS002G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04LogArgument = N3.frac (269178035386103746427521093950320669920121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (269178035386103746427521093950320669920121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269178035386103746427521093950320669920120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P04LogPositive.lo = N3.frac (551253534265) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G017082P04LogPositive.hi = N3.frac (1102507070383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G017082P04LogValue.lo = N3.frac (551253534265) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G017082P04LogValue.hi = N3.frac (1102507070383) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (551253534265 : Int) * 549755813888 = (551253534265 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G017082P04LogPositive.lo = q11EdgeS002G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1102507070383 : Int) * 1099511627776 = (1102507070383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G017082P04LogPositive.hi = q11EdgeS002G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P04AtanMagnitude : Rat := ((516045937350862233739 : Rat) / 53615538137500000000)
def q11EdgeS002G017082P04AtanReduced : Rat := ((53615538137500000000 : Rat) / 516045937350862233739)
def q11EdgeS002G017082P04AtanRatio : Rat := ((53615538137500000000 : Rat) / 516045937350862233739)
def q11EdgeS002G017082P04AtanDown : Rat := ((28558943761 : Rat) / 274877906944)
def q11EdgeS002G017082P04AtanUp : Rat := ((114235775045 : Rat) / 1099511627776)
def q11EdgeS002G017082P04AtanIndex : Nat := 0
theorem q11EdgeS002G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P04AtanArgument = q11EdgeS002G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P04AtanArgument = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (516045937350862233739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516045937350862233739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P04AtanMagnitude = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516045937350862233739 : Int) * 53615538137500000000 = (516045937350862233739 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082P04AtanArgument = q11EdgeS002G017082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P04AtanMagnitude = q11EdgeS002G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P04AtanMagnitude = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (516045937350862233739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462430399213362233738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (516045937350862233739 : Int) = (53615538137500000000 : Int) * 1 * (516045937350862233739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P04AtanMagnitude) = N3.frac (53615538137500000000) (516045937350862233739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P04AtanReduced = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hInt14 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 516045937350862233739 = (53615538137500000000 : Int) * 516045937350862233739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P04AtanMagnitude) = q11EdgeS002G017082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P04AtanIndex_exact : atIdx q11EdgeS002G017082P04AtanReduced = q11EdgeS002G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P04AtanReduced = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (516045937350862233739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516045937350862233738 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 516045937350862233739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87121632250862233738 rfl
  have hBridge13 : q11EdgeS002G017082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P04AtanIndex]
theorem q11EdgeS002G017082P04AtanRatio_exact : (q11EdgeS002G017082P04AtanReduced - (q11EdgeS002G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P04AtanReduced * ((q11EdgeS002G017082P04AtanIndex : Rat) / 4)) = q11EdgeS002G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P04AtanReduced = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 516045937350862233739) * (516045937350862233739 : Int) = (53615538137500000000 : Int) * 516045937350862233739 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P04AtanReduced - ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (516045937350862233739) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 516045937350862233739 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P04AtanReduced * ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P04AtanReduced * ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (516045937350862233739 : Int) = (53615538137500000000 : Int) * 516045937350862233739 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P04AtanReduced - ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P04AtanReduced * ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (516045937350862233739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P04AtanRatio = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hInt35 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (516045937350862233739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 516045937350862233739 = (53615538137500000000 : Int) * 516045937350862233739 := rfl
  have hBridge38 : ((q11EdgeS002G017082P04AtanReduced - ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P04AtanReduced * ((q11EdgeS002G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P04AtanDown_exact : rdn q11EdgeS002G017082P04AtanRatio = q11EdgeS002G017082P04AtanDown := by
  have hBridge1 : q11EdgeS002G017082P04AtanRatio = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hInt2 : 0 < (516045937350862233739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114235775044 : Int) * 516045937350862233739 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65616874356248990484 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((114235775044 : Int)+1) * 516045937350862233739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450429062994613243254 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P04AtanRatio) = N3.frac (114235775044) 1099511627776 := root129_rdn_cert (114235775044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114235775044 : Int) * 274877906944 = (28558943761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P04AtanRatio) = q11EdgeS002G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P04AtanUp_exact : rup q11EdgeS002G017082P04AtanRatio = q11EdgeS002G017082P04AtanUp := by
  have hBridge1 : q11EdgeS002G017082P04AtanRatio = N3.frac (53615538137500000000) (516045937350862233739) := rfl
  have hInt2 : 0 < (516045937350862233739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114235775045 : Int)-1) * 516045937350862233739 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65616874356248990483 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (114235775045 : Int) * 516045937350862233739 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450429062994613243255 rfl
  have hBridge5 : (rup q11EdgeS002G017082P04AtanRatio) = N3.frac (114235775045) 1099511627776 := root129_rup_cert (114235775045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P04AtanUp = N3.frac (114235775045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114235775045 : Int) * 1099511627776 = (114235775045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P04AtanRatio) = q11EdgeS002G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P04AtanH0 : Rat := ((8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G017082P04AtanH1 : Rat := ((37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G017082P04AtanH2 : Rat := ((296646186315559032697516163722529818222316084469328417963615089388980133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G017082P04AtanH3 : Rat := ((560486793778435751956785334181583262132651045375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G017082P04AtanH4 : Rat := ((823795981566361910184407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P04AtanP1 : Rat := ((815613268743960825121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G017082P04AtanP2 : Rat := ((665225004151208464235308320170719144664641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G017082P04AtanP3 : Rat := ((542566340085982044643674639303809755666137272505445683193246561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G017082P04AtanP4 : Rat := ((442524306147975318474397668110000362759064100588961991717740300581266621616355658881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G017082P04AtanP5 : Rat := ((360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G017082P04AtanP6 : Rat := ((294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G017082P04AtanH6_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 6 0 = q11EdgeS002G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P04AtanH5_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 5 1 = q11EdgeS002G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-815613268743960825121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH6)) = q11EdgeS002G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 5 0 q11EdgeS002G017082P04AtanH6 q11EdgeS002G017082P04AtanH5 q11EdgeS002G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b532aa862bcd564d : q11EdgeS002G017082P04AtanH4 = N3.frac (823795981566361910184407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanH4_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 4 2 = q11EdgeS002G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH4 = N3.frac (823795981566361910184407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b532aa862bcd564d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-815613268743960825121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-815613268743960825121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH5) = N3.frac (-815613268743960825121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-815613268743960825121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823795981566361910184407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH5)) = N3.frac (823795981566361910184407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823795981566361910184407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823795981566361910184407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH5)) = q11EdgeS002G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 4 1 q11EdgeS002G017082P04AtanH5 q11EdgeS002G017082P04AtanH4 q11EdgeS002G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c963f6c7ab965b2d : q11EdgeS002G017082P04AtanH3 = N3.frac (560486793778435751956785334181583262132651045375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanH3_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 3 3 = q11EdgeS002G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH3 = N3.frac (560486793778435751956785334181583262132651045375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c963f6c7ab965b2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH4 = N3.frac (823795981566361910184407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b532aa862bcd564d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-815613268743960825121 : Int) * (823795981566361910184407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-671898933303480134613701388630973124988088247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH4) = N3.frac (-671898933303480134613701388630973124988088247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-671898933303480134613701388630973124988088247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560486793778435751956785334181583262132651045375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH4)) = N3.frac (560486793778435751956785334181583262132651045375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560486793778435751956785334181583262132651045375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560486793778435751956785334181583262132651045375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH4)) = q11EdgeS002G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 3 2 q11EdgeS002G017082P04AtanH4 q11EdgeS002G017082P04AtanH3 q11EdgeS002G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1ee85dc031e5d9a : q11EdgeS002G017082P04AtanH2 = N3.frac (296646186315559032697516163722529818222316084469328417963615089388980133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanH2_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 2 4 = q11EdgeS002G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH2 = N3.frac (296646186315559032697516163722529818222316084469328417963615089388980133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1ee85dc031e5d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH3 = N3.frac (560486793778435751956785334181583262132651045375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c963f6c7ab965b2d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-815613268743960825121 : Int) * (560486793778435751956785334181583262132651045375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-457140465961452269150339912468769337394514577560289941372348210865375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH3) = N3.frac (-457140465961452269150339912468769337394514577560289941372348210865375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-457140465961452269150339912468769337394514577560289941372348210865375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296646186315559032697516163722529818222316084469328417963615089388980133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH3)) = N3.frac (296646186315559032697516163722529818222316084469328417963615089388980133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296646186315559032697516163722529818222316084469328417963615089388980133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296646186315559032697516163722529818222316084469328417963615089388980133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH3)) = q11EdgeS002G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 2 3 q11EdgeS002G017082P04AtanH3 q11EdgeS002G017082P04AtanH2 q11EdgeS002G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_093a8f331e94a0c8 : q11EdgeS002G017082P04AtanH1 = N3.frac (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanH1_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 1 5 = q11EdgeS002G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH1 = N3.frac (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_093a8f331e94a0c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH2 = N3.frac (296646186315559032697516163722529818222316084469328417963615089388980133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1ee85dc031e5d9a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-815613268743960825121 : Int) * (296646186315559032697516163722529818222316084469328417963615089388980133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-241948565681263123445661210622584333837996982645193412358045511395602849921076475471356321093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH2) = N3.frac (-241948565681263123445661210622584333837996982645193412358045511395602849921076475471356321093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-241948565681263123445661210622584333837996982645193412358045511395602849921076475471356321093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH2)) = N3.frac (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH2)) = q11EdgeS002G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 1 4 q11EdgeS002G017082P04AtanH2 q11EdgeS002G017082P04AtanH1 q11EdgeS002G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c54ea381ffc14afb : q11EdgeS002G017082P04AtanH0 = N3.frac (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanH0_exact : hsum (-q11EdgeS002G017082P04AtanDown ^ 2) 0 6 = q11EdgeS002G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge8 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (-815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P04AtanH0 = N3.frac (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c54ea381ffc14afb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P04AtanH1 = N3.frac (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_093a8f331e94a0c8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-815613268743960825121 : Int) * (37402476276980039750795215111182724082393138932301308499397829992673363569705385854797827187387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-30505955935386140504506689506643712383997156467889978214254110583032718050625712500189070171017032861682399203948827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH1) = N3.frac (-30505955935386140504506689506643712383997156467889978214254110583032718050625712500189070171017032861682399203948827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-30505955935386140504506689506643712383997156467889978214254110583032718050625712500189070171017032861682399203948827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH1)) = N3.frac (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P04AtanDown ^ 2)) * q11EdgeS002G017082P04AtanH1)) = q11EdgeS002G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P04AtanDown ^ 2) 0 5 q11EdgeS002G017082P04AtanH1 q11EdgeS002G017082P04AtanH0 q11EdgeS002G017082P04AtanH1_exact hBridge33
theorem q11EdgeS002G017082P04AtanP0_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d079665ee1ecc670 : q11EdgeS002G017082P04AtanP1 = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP1_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP1 = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d079665ee1ecc670
  have hBridge2 : q11EdgeS002G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP0 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (815613268743960825121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (815613268743960825121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP0 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 0 q11EdgeS002G017082P04AtanP0 q11EdgeS002G017082P04AtanP1 q11EdgeS002G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_86dbfec879716672 : q11EdgeS002G017082P04AtanP2 = N3.frac (665225004151208464235308320170719144664641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP2_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP2 = N3.frac (665225004151208464235308320170719144664641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_86dbfec879716672
  have hBridge2 : q11EdgeS002G017082P04AtanP1 = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d079665ee1ecc670
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (815613268743960825121 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (665225004151208464235308320170719144664641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP1 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (665225004151208464235308320170719144664641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (665225004151208464235308320170719144664641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (665225004151208464235308320170719144664641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP1 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 1 q11EdgeS002G017082P04AtanP1 q11EdgeS002G017082P04AtanP2 q11EdgeS002G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a17f1c1a675164a8 : q11EdgeS002G017082P04AtanP3 = N3.frac (542566340085982044643674639303809755666137272505445683193246561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP3_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP3 = N3.frac (542566340085982044643674639303809755666137272505445683193246561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a17f1c1a675164a8
  have hBridge2 : q11EdgeS002G017082P04AtanP2 = N3.frac (665225004151208464235308320170719144664641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_86dbfec879716672
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (665225004151208464235308320170719144664641 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (542566340085982044643674639303809755666137272505445683193246561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP2 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (542566340085982044643674639303809755666137272505445683193246561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542566340085982044643674639303809755666137272505445683193246561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (542566340085982044643674639303809755666137272505445683193246561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP2 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 2 q11EdgeS002G017082P04AtanP2 q11EdgeS002G017082P04AtanP3 q11EdgeS002G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_52355493a8c4ee80 : q11EdgeS002G017082P04AtanP4 = N3.frac (442524306147975318474397668110000362759064100588961991717740300581266621616355658881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP4_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP4 = N3.frac (442524306147975318474397668110000362759064100588961991717740300581266621616355658881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_52355493a8c4ee80
  have hBridge2 : q11EdgeS002G017082P04AtanP3 = N3.frac (542566340085982044643674639303809755666137272505445683193246561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a17f1c1a675164a8
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542566340085982044643674639303809755666137272505445683193246561 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (442524306147975318474397668110000362759064100588961991717740300581266621616355658881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP3 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (442524306147975318474397668110000362759064100588961991717740300581266621616355658881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442524306147975318474397668110000362759064100588961991717740300581266621616355658881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (442524306147975318474397668110000362759064100588961991717740300581266621616355658881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP3 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 3 q11EdgeS002G017082P04AtanP3 q11EdgeS002G017082P04AtanP4 q11EdgeS002G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29d23cb22c3fc474 : q11EdgeS002G017082P04AtanP5 = N3.frac (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP5_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP5 = N3.frac (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29d23cb22c3fc474
  have hBridge2 : q11EdgeS002G017082P04AtanP4 = N3.frac (442524306147975318474397668110000362759064100588961991717740300581266621616355658881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_52355493a8c4ee80
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442524306147975318474397668110000362759064100588961991717740300581266621616355658881 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP4 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP4 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 4 q11EdgeS002G017082P04AtanP4 q11EdgeS002G017082P04AtanP5 q11EdgeS002G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ac952bd8ef08f5f : q11EdgeS002G017082P04AtanP6 = N3.frac (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanP6_exact : (q11EdgeS002G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P04AtanP6 = N3.frac (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6ac952bd8ef08f5f
  have hBridge2 : q11EdgeS002G017082P04AtanP5 = N3.frac (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_29d23cb22c3fc474
  have hBridge3 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28558943761 : Int) * (28558943761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (815613268743960825121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P04AtanDown ^ 2) = (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanDown) := pow_two q11EdgeS002G017082P04AtanDown
  have hBridge10 : (q11EdgeS002G017082P04AtanDown ^ 2) = N3.frac (815613268743960825121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360928695836003389022189987474532423431699946172686663188589005555626810989868952923225683798106371549601 : Int) * (815613268743960825121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P04AtanP5 * (q11EdgeS002G017082P04AtanDown ^ 2)) = N3.frac (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P04AtanP5 * (q11EdgeS002G017082P04AtanDown ^ 2)) = q11EdgeS002G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P04AtanDown ^ 2) 5 q11EdgeS002G017082P04AtanP5 q11EdgeS002G017082P04AtanP6 q11EdgeS002G017082P04AtanP5_exact hBridge19
def q11EdgeS002G017082P04AtanSeries : QI := ⟨((238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Rat) / (45045 * 2 ^ 494)), ((238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G017082P04AtanShifted : QI := ⟨((238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Rat) / (45045 * 2 ^ 494)), ((238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G017082P04AtanPositive : QI := ⟨((64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Rat) / (859165191650390625 * 2 ^ 494)), ((64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G017082P04AtanValue : QI := ⟨((1613281450613 : Rat) / 1099511627776), ((1613281450615 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8df624eeefb24d88 : q11EdgeS002G017082P04AtanSeries.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e806d27b9dd966dc : q11EdgeS002G017082P04AtanSeries.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanSeries_exact : atser q11EdgeS002G017082P04AtanRatio = q11EdgeS002G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P04AtanRatio q11EdgeS002G017082P04AtanDown q11EdgeS002G017082P04AtanUp q11EdgeS002G017082P04AtanH0 q11EdgeS002G017082P04AtanP6 q11EdgeS002G017082P04AtanSeries
    q11EdgeS002G017082P04AtanDown_exact q11EdgeS002G017082P04AtanUp_exact q11EdgeS002G017082P04AtanH0_exact q11EdgeS002G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04AtanDown = N3.frac (28558943761) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G017082P04AtanUp = N3.frac (114235775045) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P04AtanH0 = N3.frac (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c54ea381ffc14afb
  have hBridge7 : q11EdgeS002G017082P04AtanP6 = N3.frac (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6ac952bd8ef08f5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (28558943761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28558943761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28558943761 : Int) * (8502491010971293263904672932180707652278583879292283315813298179773931403089238960534212965652497510600502974946871013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (242822162610737198309291685535247796930606420513429531697590584692087374634697397138186686602466701074432265799820881223188099893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) = N3.frac (242822162610737198309291685535247796930606420513429531697590584692087374634697397138186686602466701074432265799820881223188099893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28558943761 : Int) * (294378233394297526543463218396883273107066364603244308045583635029269832504778306953823070052531474594530953061436559338326721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) = N3.frac (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat)) = N3.frac (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((242822162610737198309291685535247796930606420513429531697590584692087374634697397138186686602466701074432265799820881223188099893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) - ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat))) = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((242822162610737198309291685535247796930606420513429531697590584692087374634697397138186686602466701074432265799820881223188099893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8407131411970275198656170776368649974346312038398775271617182857222866735397853432067028281574609698627609766655297476012612196882537681 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (238512610338289693451168588703872838132040164647239745211262367047770441817333375129600349821799506151165839981595217818414924724727738270255451377846489 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) + ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat))) = N3.frac (238512610338289693451168588703872838132040164647239745211262367047770441817333375129600349821799506151165839981595217818414924724727738270255451377846489) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114235775045 : Int) * 274877906944 - (28558943761 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G017082P04AtanUp - q11EdgeS002G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((238512610338289693451168588703872838132040164647239745211262367047770441817333375129600349821799506151165839981595217818414924724727738270255451377846489 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) + ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P04AtanUp - q11EdgeS002G017082P04AtanDown)) = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P04AtanSeries.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8df624eeefb24d88
  have hBridge52 : q11EdgeS002G017082P04AtanSeries.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e806d27b9dd966dc
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) - ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat))) = q11EdgeS002G017082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanH0) + ((q11EdgeS002G017082P04AtanDown * q11EdgeS002G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P04AtanUp - q11EdgeS002G017082P04AtanDown)) = q11EdgeS002G017082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_193217077a668f5e : q11EdgeS002G017082P04AtanShifted.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_277f935522c331c0 : q11EdgeS002G017082P04AtanShifted.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanShifted_exact : atanS q11EdgeS002G017082P04AtanReduced = q11EdgeS002G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P04AtanReduced q11EdgeS002G017082P04AtanRatio q11EdgeS002G017082P04AtanIndex q11EdgeS002G017082P04AtanSeries q11EdgeS002G017082P04AtanShifted
    q11EdgeS002G017082P04AtanIndex_exact q11EdgeS002G017082P04AtanRatio_exact q11EdgeS002G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04AtanSeries.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8df624eeefb24d88
  have hBridge5 : q11EdgeS002G017082P04AtanSeries.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e806d27b9dd966dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P04AtanSeries.lo) = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P04AtanSeries.hi) = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P04AtanShifted.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_193217077a668f5e
  have hBridge17 : q11EdgeS002G017082P04AtanShifted.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_277f935522c331c0
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P04AtanSeries.lo) = q11EdgeS002G017082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P04AtanSeries.hi) = q11EdgeS002G017082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e6ac294864a28629 : q11EdgeS002G017082P04AtanPositive.lo = N3.frac (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7158f0085aeddd6 : q11EdgeS002G017082P04AtanPositive.hi = N3.frac (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P04AtanPositive_exact : atanP q11EdgeS002G017082P04AtanMagnitude = q11EdgeS002G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P04AtanMagnitude q11EdgeS002G017082P04AtanReduced q11EdgeS002G017082P04AtanShifted q11EdgeS002G017082P04AtanPositive
    q11EdgeS002G017082P04AtanReduced_exact q11EdgeS002G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04AtanMagnitude = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (516045937350862233739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462430399213362233738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P04AtanShifted.lo = N3.frac (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_193217077a668f5e
  have hBridge24 : q11EdgeS002G017082P04AtanShifted.hi = N3.frac (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_277f935522c331c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (238512610340385082272665907896499672751324335159237170817160622537394744282747256520516702426998115807447534689479028876703197363768766502598551997335769 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P04AtanShifted.hi) = N3.frac (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (238512610338231432030483634696746150868559929902917525268836263535138134740132820663124042697515281645174527936383728482732003513218970867731055391717159 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P04AtanShifted.lo) = N3.frac (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P04AtanPositive.lo = N3.frac (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6ac294864a28629
  have hBridge46 : q11EdgeS002G017082P04AtanPositive.hi = N3.frac (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7158f0085aeddd6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P04AtanShifted.hi) = q11EdgeS002G017082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P04AtanShifted.lo) = q11EdgeS002G017082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P04AtanValue_exact : atanI q11EdgeS002G017082P04AtanArgument = q11EdgeS002G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P04AtanArgument q11EdgeS002G017082P04AtanMagnitude q11EdgeS002G017082P04AtanPositive q11EdgeS002G017082P04AtanValue
    q11EdgeS002G017082P04AtanMagnitude_exact q11EdgeS002G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04AtanArgument = N3.frac (516045937350862233739) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (516045937350862233739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516045937350862233739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P04AtanPositive.lo = N3.frac (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6ac294864a28629
  have hBridge10 : q11EdgeS002G017082P04AtanPositive.hi = N3.frac (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7158f0085aeddd6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613281450613 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12749368488722937796459734085221019288354971516825537851379769291108241988927999584030252482863621442273799815767862107172809167377997944988390337691384978296052645888 rfl
  have hInt13 : (64477003432160712490761002353810669634702673759796645237976176567176851006672141584388312852880654961821474444822035162446882582699096172423580405699211426208868383563 : Int) * 1099511627776 < ((1613281450613 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31194120089084521598097780669789348287409279525781845114386082348368279878302107402944493896041064758005701469345813307928895227769983558643434967908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P04AtanPositive.lo) = N3.frac (1613281450613) 1099511627776 := root129_rdn_cert (1613281450613 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613281450615 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13971199279427747737702913105166814251276229008736629544052193686584344086703948260964521822766712929038718608947951973557260589049356316525010316586226466087675887615 rfl
  have hInt17 : (64477003432201790109430546479739439328426186226308506721475808502822333629634943694479934119776826595127339058695457603037879581208210151055246928728162736620093916341 : Int) * 1099511627776 ≤ (1613281450615 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29972289298379711656854601649843553324488022033870753421713657952892177780526158726010224556137973271240782676165723441544443806098625187106814989013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G017082P04AtanPositive.hi) = N3.frac (1613281450615) 1099511627776 := root129_rup_cert (1613281450615 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P04AtanValue.lo = N3.frac (1613281450613) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P04AtanValue.hi = N3.frac (1613281450615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613281450613 : Int) * 1099511627776 = (1613281450613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P04AtanPositive.lo) = q11EdgeS002G017082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613281450615 : Int) * 1099511627776 = (1613281450615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P04AtanPositive.hi) = q11EdgeS002G017082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P04 : EV := ⟨⟨((-625065491515 : Rat) / 1099511627776), ((-78133186249 : Rat) / 137438953472)⟩, ⟨((551253534265 : Rat) / 1099511627776), ((1102507070383 : Rat) / 2199023255552)⟩, ⟨((1613281450613 : Rat) / 1099511627776), ((1613281450615 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P04AtU_exact : edge q11EdgeS002G017082P04U q11EdgeS002G017082Y = q11EdgeS002G017082P04 := by
  refine q11Edge082_exact q11EdgeS002G017082P04U q11EdgeS002G017082Y q11EdgeS002G017082P04LogArgument q11EdgeS002G017082P04AtanArgument q11EdgeS002G017082P04LogValue q11EdgeS002G017082P04AtanValue q11EdgeS002G017082P04
    q11EdgeS002G017082P04LogArgument_exact q11EdgeS002G017082P04AtanArgument_exact q11EdgeS002G017082P04LogValue_exact q11EdgeS002G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P04U = N3.frac (516045937350862233739) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (516045937350862233739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516045937350862233739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P04LogValue.lo = N3.frac (551253534265) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G017082P04LogValue.hi = N3.frac (1102507070383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (551253534265 : Int) * (1099511627776 : Int) = (551253534265 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) = N3.frac (551253534265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1102507070383 : Int) * (2199023255552 : Int) = (1102507070383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) = N3.frac (1102507070383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P04AtanValue.lo = N3.frac (1613281450613) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P04AtanValue.hi = N3.frac (1613281450615) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((551253534265 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548258093511 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-548258093511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (516045937350862233739 : Int) * (-548258093511 : Int) * (345526063688568927065661767680000 : Int) = (-282926361776080674161755001167629 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (-282926361776080674161755001167629) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1613281450613 : Int) * (2159537898053555794160386048 : Int) = (540605957136641401583046875 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.lo) = N3.frac (540605957136641401583046875) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-282926361776080674161755001167629 : Int) * 2159537898053555794160386048 + (540605957136641401583046875 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-196429408634218049908467501167629 : Int) * 345526063688568927065661767680000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.lo)) = N3.frac (-196429408634218049908467501167629) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1102507070383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1096516185169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1096516185169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (516045937350862233739 : Int) * (-1096516185169 : Int) * (691052127377137854131323535360000 : Int) = (-565852722595928226412362283216891 : Int) * 314254124249208805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (-565852722595928226412362283216891) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1613281450615 : Int) * (2159537898053555794160386048 : Int) = (540605957137311595809765625 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.hi) = N3.frac (540605957137311595809765625) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-565852722595928226412362283216891 : Int) * 2159537898053555794160386048 + (540605957137311595809765625 : Int) * 691052127377137854131323535360000) * (691052127377137854131323535360000 : Int) = (-392858816311988515753237283216891 : Int) * 691052127377137854131323535360000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.hi)) = N3.frac (-392858816311988515753237283216891) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-625065491515 : Int) * 345526063688568927065661767680000 ≤ (-196429408634218049908467501167629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252373255474549479227998806736896 rfl
  have hInt80 : (-196429408634218049908467501167629 : Int) * 1099511627776 < ((-625065491515 : Int)+1) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93152808214019447837662960943103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.lo))) = N3.frac (-625065491515) 1099511627776 := root129_rdn_cert (-625065491515 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691052127377137854131323535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-625065489992 : Int)-1) * 691052127377137854131323535360000 < (-392858816311988515753237283216891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348648679244160988035712584515583 rfl
  have hInt84 : (-392858816311988515753237283216891 : Int) * 1099511627776 ≤ (-625065489992 : Int) * 691052127377137854131323535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342403448132976866095610950844416 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.hi))) = N3.frac (-625065489992) 1099511627776 := root129_rup_cert (-625065489992 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P04.g.lo = N3.frac (-625065491515) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-625065491515 : Int) * 1099511627776 = (-625065491515 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.lo))) = q11EdgeS002G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P04.g.hi = N3.frac (-78133186249) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-625065489992 : Int) * 137438953472 = (-78133186249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P04AtanValue.hi))) = q11EdgeS002G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P04.l.lo = N3.frac (551253534265) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (551253534265 : Int) * 1099511627776 = (551253534265 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.lo) = q11EdgeS002G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P04.l.hi = N3.frac (1102507070383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1102507070383 : Int) * 2199023255552 = (1102507070383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P04LogValue.hi) = q11EdgeS002G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P04.a.lo = N3.frac (1613281450613) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613281450613 : Int) * 1099511627776 = (1613281450613 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P04AtanValue.lo = q11EdgeS002G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P04.a.hi = N3.frac (1613281450615) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613281450615 : Int) * 1099511627776 = (1613281450615 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P04AtanValue.hi = q11EdgeS002G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P04_exact : edge (q11EdgeS002G017082X - pinnedEdge 4) q11EdgeS002G017082Y = q11EdgeS002G017082P04 := by
  rw [q11EdgeS002G017082P04U_exact]
  exact q11EdgeS002G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
