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
def q11EdgeS002G017082F03U : Rat := ((1851625965409999654989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082F03LogArgument : Rat := ((3431393341710286955774354345861099032590121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082F03AtanArgument : Rat := ((1851625965409999654989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082F03U_exact : q11EdgeS002G017082X + frequencyEdge 3 = q11EdgeS002G017082F03U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 2 + (7 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (1851625965409999654989 : Int) * 314254124249208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G017082X + frequencyEdge 3) = N3.frac (1851625965409999654989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082F03U = N3.frac (1851625965409999654989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1851625965409999654989 : Int) * 314254124249208805000 = (1851625965409999654989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X + frequencyEdge 3) = q11EdgeS002G017082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082F03LogArgument_exact : q11EdgeS002G017082F03U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082F03LogArgument := by
  have hBridge1 : q11EdgeS002G017082F03U = N3.frac (1851625965409999654989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851625965409999654989 : Int) * (1851625965409999654989 : Int) * (98755654607637165478828668489528025000000 : Int) = (3428518715780513238805448095861099032590121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082F03U * q11EdgeS002G017082F03U) = N3.frac (3428518715780513238805448095861099032590121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03U ^ 2) = (q11EdgeS002G017082F03U * q11EdgeS002G017082F03U) := pow_two q11EdgeS002G017082F03U
  have hBridge8 : (q11EdgeS002G017082F03U ^ 2) = N3.frac (3428518715780513238805448095861099032590121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3428518715780513238805448095861099032590121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082F03U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082F03LogArgument = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 = (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082F03U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082F03AtanArgument_exact : q11EdgeS002G017082F03U / q11EdgeS002G017082Y = q11EdgeS002G017082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G017082F03U = N3.frac (1851625965409999654989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1851625965409999654989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (1851625965409999654989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082F03U / q11EdgeS002G017082Y) = N3.frac (1851625965409999654989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082F03AtanArgument = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1851625965409999654989 : Int) * 53615538137500000000 = (1851625965409999654989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082F03U / q11EdgeS002G017082Y) = q11EdgeS002G017082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082F03LogK : Int := 5
def q11EdgeS002G017082F03LogDown : Rat := ((74617105425 : Rat) / 68719476736)
def q11EdgeS002G017082F03LogUp : Rat := ((1193873686801 : Rat) / 1099511627776)
def q11EdgeS002G017082F03LogY : Rat := ((5897628689 : Rat) / 143336582161)
theorem q11EdgeS002G017082F03LogK_exact : logRed q11EdgeS002G017082F03LogArgument = q11EdgeS002G017082F03LogK := by
  have hBridge1 : q11EdgeS002G017082F03LogArgument = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-43503464732410725229950755092614117543719 : Int) * 3431393341710286955774354345861099032590121 + (1511584322105017299519126906619940994751641 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082F03LogArgument.num = (3431393341710286955774354345861099032590121 : Int) ∧ q11EdgeS002G017082F03LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (-43503464732410725229950755092614117543719) (1511584322105017299519126906619940994751641) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3431393341710286955774354345861099032590121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3431393341710286955774354345861099032590121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3431393341710286955774354345861099032590121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3431393341710286955774354345861099032590121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082F03LogArgument / pow2z (5 : Int)) = N3.frac (3431393341710286955774354345861099032590121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3160180947444389295322517391664896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3160180947444389295322517391664896799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3431393341710286955774354345861099032590121 : Int) * 3 ≤ (4 : Int) * 3160180947444389295322517391664896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2346543764646696313967006529076290102229637 rfl
  have hBridge42 : (q11EdgeS002G017082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3160180947444389295322517391664896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3160180947444389295322517391664896799999999 rfl
  have hInt45 : (2 : Int) * 3160180947444389295322517391664896800000000 ≤ (3431393341710286955774354345861099032590121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3973818130242082276678028254253503497770363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G017082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3431393341710286955774354345861099032590121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G017082F03LogDown_exact : rdn (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK) = q11EdgeS002G017082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogArgument = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3431393341710286955774354345861099032590121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK) = N3.frac (3431393341710286955774354345861099032590121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3160180947444389295322517391664896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193873686800 : Int) * 3160180947444389295322517391664896800000000 ≤ (3431393341710286955774354345861099032590121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3055720566372235929066752961980574126800896 rfl
  have hInt18 : (3431393341710286955774354345861099032590121 : Int) * 1099511627776 < ((1193873686800 : Int)+1) * 3160180947444389295322517391664896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104460381072153366255764429684322673199103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK)) = N3.frac (1193873686800) 1099511627776 := root129_rdn_cert (1193873686800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F03LogDown = N3.frac (74617105425) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193873686800 : Int) * 68719476736 = (74617105425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK)) = q11EdgeS002G017082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F03LogUp_exact : rup (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK) = q11EdgeS002G017082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G017082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogArgument = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3431393341710286955774354345861099032590121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (3431393341710286955774354345861099032590121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK) = N3.frac (3431393341710286955774354345861099032590121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3160180947444389295322517391664896800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193873686801 : Int)-1) * 3160180947444389295322517391664896800000000 < (3431393341710286955774354345861099032590121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3055720566372235929066752961980574126800895 rfl
  have hInt18 : (3431393341710286955774354345861099032590121 : Int) * 1099511627776 ≤ (1193873686801 : Int) * 3160180947444389295322517391664896800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104460381072153366255764429684322673199104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK)) = N3.frac (1193873686801) 1099511627776 := root129_rup_cert (1193873686801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F03LogUp = N3.frac (1193873686801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193873686801 : Int) * 1099511627776 = (1193873686801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082F03LogArgument / pow2z q11EdgeS002G017082F03LogK)) = q11EdgeS002G017082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F03LogY_exact : logCoordinate q11EdgeS002G017082F03LogDown = q11EdgeS002G017082F03LogY := by
  have hBridge1 : q11EdgeS002G017082F03LogDown = N3.frac (74617105425) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((74617105425 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (5897628689 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082F03LogDown - (1 : Rat)) = N3.frac (5897628689) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((74617105425 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143336582161 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082F03LogDown + (1 : Rat)) = N3.frac (143336582161) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5897628689 : Int) * 68719476736 * (143336582161 : Int) = (5897628689 : Int) * 68719476736 * (143336582161 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082F03LogDown - (1 : Rat)) / (q11EdgeS002G017082F03LogDown + (1 : Rat))) = N3.frac (5897628689) (143336582161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082F03LogDown = ((q11EdgeS002G017082F03LogDown - (1 : Rat)) / (q11EdgeS002G017082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082F03LogDown = N3.frac (5897628689) (143336582161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt23 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5897628689 : Int) * 143336582161 = (5897628689 : Int) * 143336582161 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082F03LogDown = q11EdgeS002G017082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082F03LogH0 : Rat := ((12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108 : Rat) / 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465)
def q11EdgeS002G017082F03LogH1 : Rat := ((206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883 : Rat) / 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665)
def q11EdgeS002G017082F03LogH2 : Rat := ((6017291390222357822403796745021984775436882261403619006368122311830368 : Rat) / 30050071271023258943287486812102402687473617426033539249406750210469865)
def q11EdgeS002G017082F03LogH3 : Rat := ((41844235318963090785327872847308209991183885999 : Rat) / 292523939056780057883603827024771441832739905013)
def q11EdgeS002G017082F03LogH4 : Rat := ((226312171858947980457620 : Rat) / 2033992202774113239562179)
def q11EdgeS002G017082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F03LogP1 : Rat := ((34782024153315858721 : Rat) / 20545375785597103429921)
def q11EdgeS002G017082F03LogP2 : Rat := ((1209789204201847778734615143357631755841 : Rat) / 422112466171399794925835248231993422558066241)
def q11EdgeS002G017082F03LogP3 : Rat := ((42078917320969440997895587158652511786149634039661922539361 : Rat) / 8672459241276553807586576280549033964638850628003907431286219396961)
def q11EdgeS002G017082F03LogP4 : Rat := ((1463589918603340143169778888838048571731449748495842598640855073311916637617281 : Rat) / 178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081)
def q11EdgeS002G017082F03LogP5 : Rat := ((50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601 : Rat) / 3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601)
def q11EdgeS002G017082F03LogP6 : Rat := ((1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321 : Rat) / 75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521)
theorem q11EdgeS002G017082F03LogH6_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 6 0 = q11EdgeS002G017082F03LogH6 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082F03LogH5_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 5 1 = q11EdgeS002G017082F03LogH5 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20545375785597103429921 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH6)) = q11EdgeS002G017082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 5 0 q11EdgeS002G017082F03LogH6 q11EdgeS002G017082F03LogH5 q11EdgeS002G017082F03LogH6_exact hBridge32
theorem q11EdgeS002G017082F03LogH4_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 4 2 = q11EdgeS002G017082F03LogH4 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH4 = N3.frac (226312171858947980457620) (2033992202774113239562179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225999133641568137729131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (1 : Int) * (225999133641568137729131 : Int) = (34782024153315858721 : Int) * 20545375785597103429921 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH5) = N3.frac (34782024153315858721) (225999133641568137729131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225999133641568137729131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2033992202774113239562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225999133641568137729131 + (34782024153315858721 : Int) * 9) * (2033992202774113239562179 : Int) = (226312171858947980457620 : Int) * 9 * 225999133641568137729131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH5)) = N3.frac (226312171858947980457620) (2033992202774113239562179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2033992202774113239562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2033992202774113239562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226312171858947980457620 : Int) * 2033992202774113239562179 = (226312171858947980457620 : Int) * 2033992202774113239562179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH5)) = q11EdgeS002G017082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 4 1 q11EdgeS002G017082F03LogH5 q11EdgeS002G017082F03LogH4 q11EdgeS002G017082F03LogH5_exact hBridge32
theorem q11EdgeS002G017082F03LogH3_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 3 3 = q11EdgeS002G017082F03LogH3 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH3 = N3.frac (41844235318963090785327872847308209991183885999) (292523939056780057883603827024771441832739905013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH4 = N3.frac (226312171858947980457620) (2033992202774113239562179) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2033992202774113239562179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41789134150968579697657689574967348833248557859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (226312171858947980457620 : Int) * (41789134150968579697657689574967348833248557859 : Int) = (7871595427787298238597610334408736847904020 : Int) * 20545375785597103429921 * 2033992202774113239562179 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH4) = N3.frac (7871595427787298238597610334408736847904020) (41789134150968579697657689574967348833248557859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41789134150968579697657689574967348833248557859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292523939056780057883603827024771441832739905013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41789134150968579697657689574967348833248557859 + (7871595427787298238597610334408736847904020 : Int) * 7) * (292523939056780057883603827024771441832739905013 : Int) = (41844235318963090785327872847308209991183885999 : Int) * 7 * 41789134150968579697657689574967348833248557859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH4)) = N3.frac (41844235318963090785327872847308209991183885999) (292523939056780057883603827024771441832739905013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292523939056780057883603827024771441832739905013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292523939056780057883603827024771441832739905013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41844235318963090785327872847308209991183885999 : Int) * 292523939056780057883603827024771441832739905013 = (41844235318963090785327872847308209991183885999 : Int) * 292523939056780057883603827024771441832739905013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH4)) = q11EdgeS002G017082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 3 2 q11EdgeS002G017082F03LogH4 q11EdgeS002G017082F03LogH3 q11EdgeS002G017082F03LogH4_exact hBridge32
theorem q11EdgeS002G017082F03LogH2_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 2 4 = q11EdgeS002G017082F03LogH2 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH2 = N3.frac (6017291390222357822403796745021984775436882261403619006368122311830368) (30050071271023258943287486812102402687473617426033539249406750210469865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH3 = N3.frac (41844235318963090785327872847308209991183885999) (292523939056780057883603827024771441832739905013) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292523939056780057883603827024771441832739905013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6010014254204651788657497362420480537494723485206707849881350042093973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (41844235318963090785327872847308209991183885999 : Int) * (6010014254204651788657497362420480537494723485206707849881350042093973 : Int) = (1455427203541206749259876520300847588431755239382231297354453947279 : Int) * 20545375785597103429921 * 292523939056780057883603827024771441832739905013 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH3) = N3.frac (1455427203541206749259876520300847588431755239382231297354453947279) (6010014254204651788657497362420480537494723485206707849881350042093973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6010014254204651788657497362420480537494723485206707849881350042093973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30050071271023258943287486812102402687473617426033539249406750210469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6010014254204651788657497362420480537494723485206707849881350042093973 + (1455427203541206749259876520300847588431755239382231297354453947279 : Int) * 5) * (30050071271023258943287486812102402687473617426033539249406750210469865 : Int) = (6017291390222357822403796745021984775436882261403619006368122311830368 : Int) * 5 * 6010014254204651788657497362420480537494723485206707849881350042093973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH3)) = N3.frac (6017291390222357822403796745021984775436882261403619006368122311830368) (30050071271023258943287486812102402687473617426033539249406750210469865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30050071271023258943287486812102402687473617426033539249406750210469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30050071271023258943287486812102402687473617426033539249406750210469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6017291390222357822403796745021984775436882261403619006368122311830368 : Int) * 30050071271023258943287486812102402687473617426033539249406750210469865 = (6017291390222357822403796745021984775436882261403619006368122311830368 : Int) * 30050071271023258943287486812102402687473617426033539249406750210469865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH3)) = q11EdgeS002G017082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 2 3 q11EdgeS002G017082F03LogH3 q11EdgeS002G017082F03LogH2 q11EdgeS002G017082F03LogH3_exact hBridge32
theorem q11EdgeS002G017082F03LogH1_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 1 5 = q11EdgeS002G017082F03LogH1 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH1 = N3.frac (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883) (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH2 = N3.frac (6017291390222357822403796745021984775436882261403619006368122311830368) (30050071271023258943287486812102402687473617426033539249406750210469865) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30050071271023258943287486812102402687473617426033539249406750210469865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (6017291390222357822403796745021984775436882261403619006368122311830368 : Int) * (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) = (209293574472253611781857288751646265360670527171208901808420425823464783383464607205439328 : Int) * 20545375785597103429921 * 30050071271023258943287486812102402687473617426033539249406750210469865 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH2) = N3.frac (209293574472253611781857288751646265360670527171208901808420425823464783383464607205439328) (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 + (209293574472253611781857288751646265360670527171208901808420425823464783383464607205439328 : Int) * 3) * (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) = (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883 : Int) * 3 * 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH2)) = N3.frac (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883) (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883 : Int) * 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 = (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883 : Int) * 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH2)) = q11EdgeS002G017082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 1 4 q11EdgeS002G017082F03LogH2 q11EdgeS002G017082F03LogH1 q11EdgeS002G017082F03LogH2_exact hBridge32
theorem q11EdgeS002G017082F03LogH0_exact : hsum (q11EdgeS002G017082F03LogY ^ 2) 0 6 = q11EdgeS002G017082F03LogH0 := by
  have hBridge1 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt2 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge6 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge8 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F03LogH0 = N3.frac (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108) (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F03LogH1 = N3.frac (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883) (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665) := rfl
  have hInt19 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34782024153315858721 : Int) * (206005962456855065975282494534511594768895930856824252595105254823801786202830354619375382883 : Int) * (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) = (7165304361901412904992680484718796127647647042888852897941664845405164363640412663880211131600181123355309672643 : Int) * 20545375785597103429921 * 617390006647148437090501911737279845510605780988959131079890503193934964258340670036509830665 := rfl
  have hBridge23 : ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH1) = N3.frac (7165304361901412904992680484718796127647647042888852897941664845405164363640412663880211131600181123355309672643) (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 + (7165304361901412904992680484718796127647647042888852897941664845405164363640412663880211131600181123355309672643 : Int) * 1) * (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) = (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108 : Int) * 1 * 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH1)) = N3.frac (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108) (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108 : Int) * 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 = (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108 : Int) * 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F03LogY ^ 2) * q11EdgeS002G017082F03LogH1)) = q11EdgeS002G017082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 0 5 q11EdgeS002G017082F03LogH1 q11EdgeS002G017082F03LogH0 q11EdgeS002G017082F03LogH1_exact hBridge32
theorem q11EdgeS002G017082F03LogP0_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F03LogP0 := by
  have hBridge1 : q11EdgeS002G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082F03LogP1_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F03LogP1 := by
  have hBridge1 : q11EdgeS002G017082F03LogP1 = N3.frac (34782024153315858721) (20545375785597103429921) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34782024153315858721 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 1 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP0 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34782024153315858721 : Int) * 20545375785597103429921 = (34782024153315858721 : Int) * 20545375785597103429921 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP0 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 0 q11EdgeS002G017082F03LogP0 q11EdgeS002G017082F03LogP1 q11EdgeS002G017082F03LogP0_exact hBridge19
theorem q11EdgeS002G017082F03LogP2_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F03LogP2 := by
  have hBridge1 : q11EdgeS002G017082F03LogP2 = N3.frac (1209789204201847778734615143357631755841) (422112466171399794925835248231993422558066241) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP1 = N3.frac (34782024153315858721) (20545375785597103429921) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (422112466171399794925835248231993422558066241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34782024153315858721 : Int) * (34782024153315858721 : Int) * (422112466171399794925835248231993422558066241 : Int) = (1209789204201847778734615143357631755841 : Int) * 20545375785597103429921 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP1 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (1209789204201847778734615143357631755841) (422112466171399794925835248231993422558066241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422112466171399794925835248231993422558066241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (422112466171399794925835248231993422558066241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1209789204201847778734615143357631755841 : Int) * 422112466171399794925835248231993422558066241 = (1209789204201847778734615143357631755841 : Int) * 422112466171399794925835248231993422558066241 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP1 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 1 q11EdgeS002G017082F03LogP1 q11EdgeS002G017082F03LogP2 q11EdgeS002G017082F03LogP1_exact hBridge19
theorem q11EdgeS002G017082F03LogP3_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F03LogP3 := by
  have hBridge1 : q11EdgeS002G017082F03LogP3 = N3.frac (42078917320969440997895587158652511786149634039661922539361) (8672459241276553807586576280549033964638850628003907431286219396961) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP2 = N3.frac (1209789204201847778734615143357631755841) (422112466171399794925835248231993422558066241) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (422112466171399794925835248231993422558066241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8672459241276553807586576280549033964638850628003907431286219396961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1209789204201847778734615143357631755841 : Int) * (34782024153315858721 : Int) * (8672459241276553807586576280549033964638850628003907431286219396961 : Int) = (42078917320969440997895587158652511786149634039661922539361 : Int) * 422112466171399794925835248231993422558066241 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP2 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (42078917320969440997895587158652511786149634039661922539361) (8672459241276553807586576280549033964638850628003907431286219396961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8672459241276553807586576280549033964638850628003907431286219396961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8672459241276553807586576280549033964638850628003907431286219396961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42078917320969440997895587158652511786149634039661922539361 : Int) * 8672459241276553807586576280549033964638850628003907431286219396961 = (42078917320969440997895587158652511786149634039661922539361 : Int) * 8672459241276553807586576280549033964638850628003907431286219396961 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP2 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 2 q11EdgeS002G017082F03LogP2 q11EdgeS002G017082F03LogP3 q11EdgeS002G017082F03LogP2_exact hBridge19
theorem q11EdgeS002G017082F03LogP4_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F03LogP4 := by
  have hBridge1 : q11EdgeS002G017082F03LogP4 = N3.frac (1463589918603340143169778888838048571731449748495842598640855073311916637617281) (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP3 = N3.frac (42078917320969440997895587158652511786149634039661922539361) (8672459241276553807586576280549033964638850628003907431286219396961) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (8672459241276553807586576280549033964638850628003907431286219396961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42078917320969440997895587158652511786149634039661922539361 : Int) * (34782024153315858721 : Int) * (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 : Int) = (1463589918603340143169778888838048571731449748495842598640855073311916637617281 : Int) * 8672459241276553807586576280549033964638850628003907431286219396961 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP3 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (1463589918603340143169778888838048571731449748495842598640855073311916637617281) (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1463589918603340143169778888838048571731449748495842598640855073311916637617281 : Int) * 178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 = (1463589918603340143169778888838048571731449748495842598640855073311916637617281 : Int) * 178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP3 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 3 q11EdgeS002G017082F03LogP3 q11EdgeS002G017082F03LogP4 q11EdgeS002G017082F03LogP3_exact hBridge19
theorem q11EdgeS002G017082F03LogP5_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F03LogP5 := by
  have hBridge1 : q11EdgeS002G017082F03LogP5 = N3.frac (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601) (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP4 = N3.frac (1463589918603340143169778888838048571731449748495842598640855073311916637617281) (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1463589918603340143169778888838048571731449748495842598640855073311916637617281 : Int) * (34782024153315858721 : Int) * (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 : Int) = (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601 : Int) * 178178934097301136245455097182476145890506718900132505362161761383531014215971333343870081 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP4 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601) (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601 : Int) * 3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 = (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601 : Int) * 3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP4 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 4 q11EdgeS002G017082F03LogP4 q11EdgeS002G017082F03LogP5 q11EdgeS002G017082F03LogP4_exact hBridge19
theorem q11EdgeS002G017082F03LogP6_exact : (q11EdgeS002G017082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F03LogP6 := by
  have hBridge1 : q11EdgeS002G017082F03LogP6 = N3.frac (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321) (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521) := rfl
  have hBridge2 : q11EdgeS002G017082F03LogP5 = N3.frac (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601) (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601) := rfl
  have hBridge3 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hInt4 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge8 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge10 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge9.trans hBridge8
  have hInt11 : (3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50906619899410968525964272415184070773031625379891145159048174649531687014129479335404407864157601 : Int) * (34782024153315858721 : Int) * (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 : Int) = (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321 : Int) * 3660753158106192851159525296359038904794192893797570559727105823195275909282645327287747734161625044505312093601 * 20545375785597103429921 := rfl
  have hBridge15 : (q11EdgeS002G017082F03LogP5 * (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321) (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321 : Int) * 75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 = (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321 : Int) * 75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 := rfl
  have hBridge19 : (q11EdgeS002G017082F03LogP5 * (q11EdgeS002G017082F03LogY ^ 2)) = q11EdgeS002G017082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03LogY ^ 2) 5 q11EdgeS002G017082F03LogP5 q11EdgeS002G017082F03LogP6 q11EdgeS002G017082F03LogP5_exact hBridge19
def q11EdgeS002G017082F03LogPositive : QI := ⟨((975286884255 : Rat) / 274877906944), ((1950573768511 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082F03LogPositive_exact : logPos q11EdgeS002G017082F03LogArgument q11EdgeS002G017082F03LogK = q11EdgeS002G017082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082F03LogArgument q11EdgeS002G017082F03LogK q11EdgeS002G017082F03LogDown q11EdgeS002G017082F03LogUp q11EdgeS002G017082F03LogY q11EdgeS002G017082F03LogH0 q11EdgeS002G017082F03LogP6 q11EdgeS002G017082F03LogPositive
    q11EdgeS002G017082F03LogDown_exact q11EdgeS002G017082F03LogUp_exact q11EdgeS002G017082F03LogY_exact q11EdgeS002G017082F03LogH0_exact q11EdgeS002G017082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03LogDown = N3.frac (74617105425) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G017082F03LogUp = N3.frac (1193873686801) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082F03LogY = N3.frac (5897628689) (143336582161) := rfl
  have hBridge7 : q11EdgeS002G017082F03LogH0 = N3.frac (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108) (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465) := rfl
  have hBridge8 : q11EdgeS002G017082F03LogP6 = N3.frac (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321) (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (74617105425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74617105424 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (143336582161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143336582160 rfl
  have hInt15 : (0 : Int) * 143336582161 ≤ (5897628689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5897628689 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G017082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5897628689 : Int) * (12691674997199859642172747832368788601239526024051470842352363342217036190028006471715926110001630960334261714000108 : Int) * (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) = (74850786574949886892451271910140730482846409640208058452504294294011117498860426681069512884549788588457962914121349889898412 : Int) * 143336582161 * 12684509692837958229267755151884069805111878377008581989454421677371631025664366059052045898870030779210906404327465 := rfl
  have hBridge21 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0) = N3.frac (74850786574949886892451271910140730482846409640208058452504294294011117498860426681069512884549788588457962914121349889898412) (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (74850786574949886892451271910140730482846409640208058452504294294011117498860426681069512884549788588457962914121349889898412 : Int) * (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) = (149701573149899773784902543820281460965692819280416116905008588588022234997720853362139025769099577176915925828242699779796824 : Int) * 1 * 1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) = N3.frac (149701573149899773784902543820281460965692819280416116905008588588022234997720853362139025769099577176915925828242699779796824) (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10780566414491968994452625972293229176244386581280510754119701854779017916054503425319245021666237901838874686065257823558190236552085808590940881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5897628689 : Int) * (1770635282904982037595073227931986323945202996570164861917886193379735745886473704422605748625069587266272114594288321 : Int) * (10780566414491968994452625972293229176244386581280510754119701854779017916054503425319245021666237901838874686065257823558190236552085808590940881 : Int) = (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 143336582161 * 75211549291603099329552360752088389376817677231991374817135590056278779669753949473197701592196526253815888809186894977578718496035521 := rfl
  have hBridge31 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) = N3.frac (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169) (10780566414491968994452625972293229176244386581280510754119701854779017916054503425319245021666237901838874686065257823558190236552085808590940881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (143336582161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5897628689 : Int) * (5897628689 : Int) * (20545375785597103429921 : Int) = (34782024153315858721 : Int) * 143336582161 * 143336582161 := rfl
  have hBridge36 : (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) = N3.frac (34782024153315858721) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G017082F03LogY ^ 2) = (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogY) := pow_two q11EdgeS002G017082F03LogY
  have hBridge38 : (q11EdgeS002G017082F03LogY ^ 2) = N3.frac (34782024153315858721) (20545375785597103429921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20545375785597103429921 - (34782024153315858721 : Int) * 1) * (20545375785597103429921 : Int) = (20510593761443787571200 : Int) * 1 * 20545375785597103429921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2)) = N3.frac (20510593761443787571200) (20545375785597103429921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10780566414491968994452625972293229176244386581280510754119701854779017916054503425319245021666237901838874686065257823558190236552085808590940881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20545375785597103429921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10762315596141002152573920081379215839903571093203386798273307967862719385881588876473154977440342576234425528145312726972178405911826995032883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20510593761443787571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 20545375785597103429921 * (10762315596141002152573920081379215839903571093203386798273307967862719385881588876473154977440342576234425528145312726972178405911826995032883200 : Int) = (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 10780566414491968994452625972293229176244386581280510754119701854779017916054503425319245021666237901838874686065257823558190236552085808590940881 * (20510593761443787571200 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))) = N3.frac (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169) (10762315596141002152573920081379215839903571093203386798273307967862719385881588876473154977440342576234425528145312726972178405911826995032883200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10762315596141002152573920081379215839903571093203386798273307967862719385881588876473154977440342576234425528145312726972178405911826995032883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * (5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 : Int) = (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 1 * 10762315596141002152573920081379215839903571093203386798273307967862719385881588876473154977440342576234425528145312726972178405911826995032883200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2)))) = N3.frac (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169) (5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G017082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G017082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G017082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G017082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1193873686801 : Int) * 68719476736 - (74617105425 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193873686800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (74617105425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1193873686800 : Int) = (1 : Int) * 1099511627776 * (74617105425 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) / q11EdgeS002G017082F03LogDown) = N3.frac (1) (1193873686800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((149701573149899773784902543820281460965692819280416116905008588588022234997720853362139025769099577176915925828242699779796824 : Int) * 5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 - (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865) * (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) = (102348938410888501438469299694915860695382401489088375120838519047992384658302293913964403526128044224153746710459410630677677928515567230148418921 : Int) * 1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 * 5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) = N3.frac (102348938410888501438469299694915860695382401489088375120838519047992384658302293913964403526128044224153746710459410630677677928515567230148418921) (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G017082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((102348938410888501438469299694915860695382401489088375120838519047992384658302293913964403526128044224153746710459410630677677928515567230148418921 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) * (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Int) = (16824429014027149918136793168028607791470694420068304291840522075808397768213022368900162114534630240748935919348768315439864522811435586178049937802842820869889 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogK : Rat) * L2.lo)) = N3.frac (16824429014027149918136793168028607791470694420068304291840522075808397768213022368900162114534630240748935919348768315439864522811435586178049937802842820869889) (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((149701573149899773784902543820281460965692819280416116905008588588022234997720853362139025769099577176915925828242699779796824 : Int) * 5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 + (10442549442216053325950380434107518684854876856500972891106649176313331406178881056246865843227532702482955505111970397467241169 : Int) * 1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865) * (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) = (102348938410888506262927141998732497284458162046762007523791626751441860349574213370723513180771092210205766281579519177803121290245890860013838999 : Int) * 1818154265759468872988923661196062005567478012783129945733538548323318225040717105233293354758527263844962936571164772921351865 * 5381157798070501076286960040689607919951785546601693399136653983931359692940794438236577488720171288117212764072656363486089202955913497516441600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) = N3.frac (102348938410888506262927141998732497284458162046762007523791626751441860349574213370723513180771092210205766281579519177803121290245890860013838999) (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193873686800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((102348938410888506262927141998732497284458162046762007523791626751441860349574213370723513180771092210205766281579519177803121290245890860013838999 : Int) * 1193873686800 + (1 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) * (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) = (102348938411929694677663116853641484603801851454482072588605308492434367388961409025490266278819730264747366358291316381390491300422487212051653271 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 * 1193873686800 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) / q11EdgeS002G017082F03LogDown)) = N3.frac (102348938411929694677663116853641484603801851454482072588605308492434367388961409025490266278819730264747366358291316381390491300422487212051653271) (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G017082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((102348938411929694677663116853641484603801851454482072588605308492434367388961409025490266278819730264747366358291316381390491300422487212051653271 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600) * (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Int) = (16824429014031121755163042307492021230845735957591155070860110934415754559162507958739969942285936025419791886478680514797805937127272828616288720225534471602431 : Int) * 1243047451354285748622287769399299429508862461264991175200567070288144089069323515232649399894359567555076148500783619965286605882816017926298009600 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) / q11EdgeS002G017082F03LogDown)) + ((q11EdgeS002G017082F03LogK : Rat) * L2.hi)) = N3.frac (16824429014031121755163042307492021230845735957591155070860110934415754559162507958739969942285936025419791886478680514797805937127272828616288720225534471602431) (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901147537020 : Int) * 4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 ≤ (16824429014027149918136793168028607791470694420068304291840522075808397768213022368900162114534630240748935919348768315439864522811435586178049937802842820869889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4036144165312583218995018917248064375080834936183633508510711293524113687100071499117356998654189798669115437416846268392482407946641559051266934927238694436864 rfl
  have hInt114 : (16824429014027149918136793168028607791470694420068304291840522075808397768213022368900162114534630240748935919348768315439864522811435586178049937802842820869889 : Int) * 1099511627776 < ((3901147537020 : Int)+1) * 4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705705548410735829399328347611323707457245131508135806066647220453486750328683365509143702847120807543791012857749449858885564933973743707133065072761305563135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogK : Rat) * L2.lo))) = N3.frac (3901147537020) 1099511627776 := root129_rdn_cert (3901147537020 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901147537022 : Int)-1) * 4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 < (16824429014031121755163042307492021230845735957591155070860110934415754559162507958739969942285936025419791886478680514797805937127272828616288720225534471602431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3661375445581442741737621576915289361906197704269679511582126445223158724293908408355705310130671998708722163152637076990950244617097064438860711188955928723455 rfl
  have hInt118 : (16824429014031121755163042307492021230845735957591155070860110934415754559162507958739969942285936025419791886478680514797805937127272828616288720225534471602431 : Int) * 1099511627776 ≤ (3901147537022 : Int) * 4741849713723319048394347264859388082538080067691769314577358513977600437428754864626500701501310606212906450274595718251367972880615302758400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1080474268141876306656725687944098720631882363422089802995232068754441713134846456270795391370638607504184287121958641260417728263518238319539288811044071276544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) / q11EdgeS002G017082F03LogDown)) + ((q11EdgeS002G017082F03LogK : Rat) * L2.hi))) = N3.frac (3901147537022) 1099511627776 := root129_rup_cert (3901147537022 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G017082F03LogPositive.lo = N3.frac (975286884255) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G017082F03LogPositive.hi = N3.frac (1950573768511) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901147537020 : Int) * 274877906944 = (975286884255 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogK : Rat) * L2.lo))) = q11EdgeS002G017082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901147537022 : Int) * 549755813888 = (1950573768511 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F03LogY * q11EdgeS002G017082F03LogP6) / ((1 : Rat) - (q11EdgeS002G017082F03LogY ^ 2))))) + ((q11EdgeS002G017082F03LogUp - q11EdgeS002G017082F03LogDown) / q11EdgeS002G017082F03LogDown)) + ((q11EdgeS002G017082F03LogK : Rat) * L2.hi))) = q11EdgeS002G017082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G017082F03LogValue : QI := ⟨((975286884255 : Rat) / 274877906944), ((1950573768511 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082F03LogValue_exact : logI q11EdgeS002G017082F03LogArgument = q11EdgeS002G017082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082F03LogArgument q11EdgeS002G017082F03LogK q11EdgeS002G017082F03LogPositive q11EdgeS002G017082F03LogValue q11EdgeS002G017082F03LogK_exact q11EdgeS002G017082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03LogArgument = N3.frac (3431393341710286955774354345861099032590121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (3431393341710286955774354345861099032590121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3431393341710286955774354345861099032590120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F03LogPositive.lo = N3.frac (975286884255) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G017082F03LogPositive.hi = N3.frac (1950573768511) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G017082F03LogValue.lo = N3.frac (975286884255) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G017082F03LogValue.hi = N3.frac (1950573768511) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975286884255 : Int) * 274877906944 = (975286884255 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G017082F03LogPositive.lo = q11EdgeS002G017082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950573768511 : Int) * 549755813888 = (1950573768511 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G017082F03LogPositive.hi = q11EdgeS002G017082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082F03AtanMagnitude : Rat := ((1851625965409999654989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082F03AtanReduced : Rat := ((53615538137500000000 : Rat) / 1851625965409999654989)
def q11EdgeS002G017082F03AtanRatio : Rat := ((53615538137500000000 : Rat) / 1851625965409999654989)
def q11EdgeS002G017082F03AtanDown : Rat := ((31837373591 : Rat) / 1099511627776)
def q11EdgeS002G017082F03AtanUp : Rat := ((3979671699 : Rat) / 137438953472)
def q11EdgeS002G017082F03AtanIndex : Nat := 0
theorem q11EdgeS002G017082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082F03AtanArgument = q11EdgeS002G017082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082F03AtanArgument = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (1851625965409999654989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851625965409999654989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082F03AtanMagnitude = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1851625965409999654989 : Int) * 53615538137500000000 = (1851625965409999654989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082F03AtanArgument = q11EdgeS002G017082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082F03AtanMagnitude = q11EdgeS002G017082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G017082F03AtanMagnitude = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (1851625965409999654989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1798010427272499654988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (1851625965409999654989 : Int) = (53615538137500000000 : Int) * 1 * (1851625965409999654989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082F03AtanMagnitude) = N3.frac (53615538137500000000) (1851625965409999654989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082F03AtanReduced = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hInt14 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 1851625965409999654989 = (53615538137500000000 : Int) * 1851625965409999654989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082F03AtanMagnitude) = q11EdgeS002G017082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082F03AtanIndex_exact : atIdx q11EdgeS002G017082F03AtanReduced = q11EdgeS002G017082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G017082F03AtanReduced = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1851625965409999654989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851625965409999654988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 1851625965409999654989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422701660309999654988 rfl
  have hBridge13 : q11EdgeS002G017082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082F03AtanIndex]
theorem q11EdgeS002G017082F03AtanRatio_exact : (q11EdgeS002G017082F03AtanReduced - (q11EdgeS002G017082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082F03AtanReduced * ((q11EdgeS002G017082F03AtanIndex : Rat) / 4)) = q11EdgeS002G017082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G017082F03AtanReduced = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 1851625965409999654989) * (1851625965409999654989 : Int) = (53615538137500000000 : Int) * 1851625965409999654989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082F03AtanReduced - ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (1851625965409999654989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1851625965409999654989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082F03AtanReduced * ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082F03AtanReduced * ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (1851625965409999654989 : Int) = (53615538137500000000 : Int) * 1851625965409999654989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F03AtanReduced - ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F03AtanReduced * ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (1851625965409999654989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082F03AtanRatio = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hInt35 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1851625965409999654989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 1851625965409999654989 = (53615538137500000000 : Int) * 1851625965409999654989 := rfl
  have hBridge38 : ((q11EdgeS002G017082F03AtanReduced - ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F03AtanReduced * ((q11EdgeS002G017082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082F03AtanDown_exact : rdn q11EdgeS002G017082F03AtanRatio = q11EdgeS002G017082F03AtanDown := by
  have hBridge1 : q11EdgeS002G017082F03AtanRatio = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hInt2 : 0 < (1851625965409999654989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31837373591 : Int) * 1851625965409999654989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94629804134100004501 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((31837373591 : Int)+1) * 1851625965409999654989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756996161275899650487 rfl
  have hBridge5 : (rdn q11EdgeS002G017082F03AtanRatio) = N3.frac (31837373591) 1099511627776 := root129_rdn_cert (31837373591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31837373591 : Int) * 1099511627776 = (31837373591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082F03AtanRatio) = q11EdgeS002G017082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082F03AtanUp_exact : rup q11EdgeS002G017082F03AtanRatio = q11EdgeS002G017082F03AtanUp := by
  have hBridge1 : q11EdgeS002G017082F03AtanRatio = N3.frac (53615538137500000000) (1851625965409999654989) := rfl
  have hInt2 : 0 < (1851625965409999654989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31837373592 : Int)-1) * 1851625965409999654989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94629804134100004500 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (31837373592 : Int) * 1851625965409999654989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756996161275899650488 rfl
  have hBridge5 : (rup q11EdgeS002G017082F03AtanRatio) = N3.frac (31837373592) 1099511627776 := root129_rup_cert (31837373592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F03AtanUp = N3.frac (3979671699) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31837373592 : Int) * 137438953472 = (3979671699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082F03AtanRatio) = q11EdgeS002G017082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082F03AtanH0 : Rat := ((8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G017082F03AtanH1 : Rat := ((2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G017082F03AtanH2 : Rat := ((1223692198343219301866492642140340069147780453153819669570851072497971757493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G017082F03AtanH3 : Rat := ((144594371839308280855940551186254109054499465889055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G017082F03AtanH4 : Rat := ((13289061450546364783650407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F03AtanP1 : Rat := ((1013618357172904235281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082F03AtanP2 : Rat := ((1027422173997897262797633181212107405148961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082F03AtanP3 : Rat := ((1041413976130762390277583117354927432368853916622795343596693041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082F03AtanP4 : Rat := ((1055596323622565478344391631694700908075116132091198337699796633868907487334599379521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082F03AtanP5 : Rat := ((1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082F03AtanP6 : Rat := ((1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082F03AtanH6_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 6 0 = q11EdgeS002G017082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082F03AtanH5_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 5 1 = q11EdgeS002G017082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1013618357172904235281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH6)) = q11EdgeS002G017082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 5 0 q11EdgeS002G017082F03AtanH6 q11EdgeS002G017082F03AtanH5 q11EdgeS002G017082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06ca7206a8d62630 : q11EdgeS002G017082F03AtanH4 = N3.frac (13289061450546364783650407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanH4_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 4 2 = q11EdgeS002G017082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH4 = N3.frac (13289061450546364783650407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ca7206a8d62630
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1013618357172904235281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1013618357172904235281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH5) = N3.frac (-1013618357172904235281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1013618357172904235281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289061450546364783650407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH5)) = N3.frac (13289061450546364783650407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289061450546364783650407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289061450546364783650407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH5)) = q11EdgeS002G017082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 4 1 q11EdgeS002G017082F03AtanH5 q11EdgeS002G017082F03AtanH4 q11EdgeS002G017082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee627596fdc44786 : q11EdgeS002G017082F03AtanH3 = N3.frac (144594371839308280855940551186254109054499465889055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanH3_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 3 3 = q11EdgeS002G017082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH3 = N3.frac (144594371839308280855940551186254109054499465889055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee627596fdc44786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH4 = N3.frac (13289061450546364783650407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ca7206a8d62630
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1013618357172904235281 : Int) * (13289061450546364783650407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13470036635872578032035321808272841633979409367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH4) = N3.frac (-13470036635872578032035321808272841633979409367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13470036635872578032035321808272841633979409367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144594371839308280855940551186254109054499465889055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH4)) = N3.frac (144594371839308280855940551186254109054499465889055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144594371839308280855940551186254109054499465889055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144594371839308280855940551186254109054499465889055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH4)) = q11EdgeS002G017082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 3 2 q11EdgeS002G017082F03AtanH4 q11EdgeS002G017082F03AtanH3 q11EdgeS002G017082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35fcb21521cfb3fe : q11EdgeS002G017082F03AtanH2 = N3.frac (1223692198343219301866492642140340069147780453153819669570851072497971757493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanH2_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 2 4 = q11EdgeS002G017082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH2 = N3.frac (1223692198343219301866492642140340069147780453153819669570851072497971757493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35fcb21521cfb3fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH3 = N3.frac (144594371839308280855940551186254109054499465889055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee627596fdc44786
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1013618357172904235281 : Int) * (144594371839308280855940551186254109054499465889055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-146563509640207706946505174900492464133177476196853681484404999562749455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH3) = N3.frac (-146563509640207706946505174900492464133177476196853681484404999562749455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-146563509640207706946505174900492464133177476196853681484404999562749455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223692198343219301866492642140340069147780453153819669570851072497971757493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH3)) = N3.frac (1223692198343219301866492642140340069147780453153819669570851072497971757493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223692198343219301866492642140340069147780453153819669570851072497971757493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223692198343219301866492642140340069147780453153819669570851072497971757493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH3)) = q11EdgeS002G017082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 2 3 q11EdgeS002G017082F03AtanH3 q11EdgeS002G017082F03AtanH2 q11EdgeS002G017082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_29ead6f230736587 : q11EdgeS002G017082F03AtanH1 = N3.frac (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanH1_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 1 5 = q11EdgeS002G017082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH1 = N3.frac (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29ead6f230736587
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH2 = N3.frac (1223692198343219301866492642140340069147780453153819669570851072497971757493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35fcb21521cfb3fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1013618357172904235281 : Int) * (1223692198343219301866492642140340069147780453153819669570851072497971757493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1240356875769953634622461413839785070557728307859769802375729793828406128801057596153862746710533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH2) = N3.frac (-1240356875769953634622461413839785070557728307859769802375729793828406128801057596153862746710533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1240356875769953634622461413839785070557728307859769802375729793828406128801057596153862746710533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH2)) = N3.frac (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH2)) = q11EdgeS002G017082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 1 4 q11EdgeS002G017082F03AtanH2 q11EdgeS002G017082F03AtanH1 q11EdgeS002G017082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c500f6de1545941 : q11EdgeS002G017082F03AtanH0 = N3.frac (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanH0_exact : hsum (-q11EdgeS002G017082F03AtanDown ^ 2) 0 6 = q11EdgeS002G017082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge8 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (-1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F03AtanH0 = N3.frac (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c500f6de1545941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F03AtanH1 = N3.frac (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29ead6f230736587
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1013618357172904235281 : Int) * (2465824669612881191531627609211992907295565995014074179486457327240835377147838777680367347665034747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2499405150689427988232930391514182480284650861901171825897162334624780339754483498534620508833381993897235772872328308907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH1) = N3.frac (-2499405150689427988232930391514182480284650861901171825897162334624780339754483498534620508833381993897235772872328308907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2499405150689427988232930391514182480284650861901171825897162334624780339754483498534620508833381993897235772872328308907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH1)) = N3.frac (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F03AtanDown ^ 2)) * q11EdgeS002G017082F03AtanH1)) = q11EdgeS002G017082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F03AtanDown ^ 2) 0 5 q11EdgeS002G017082F03AtanH1 q11EdgeS002G017082F03AtanH0 q11EdgeS002G017082F03AtanH1_exact hBridge33
theorem q11EdgeS002G017082F03AtanP0_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e79e157b68693652 : q11EdgeS002G017082F03AtanP1 = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP1_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP1 = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e79e157b68693652
  have hBridge2 : q11EdgeS002G017082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP0 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1013618357172904235281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1013618357172904235281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP0 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 0 q11EdgeS002G017082F03AtanP0 q11EdgeS002G017082F03AtanP1 q11EdgeS002G017082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e37d112ab90077a9 : q11EdgeS002G017082F03AtanP2 = N3.frac (1027422173997897262797633181212107405148961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP2_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP2 = N3.frac (1027422173997897262797633181212107405148961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e37d112ab90077a9
  have hBridge2 : q11EdgeS002G017082F03AtanP1 = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e79e157b68693652
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1013618357172904235281 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1027422173997897262797633181212107405148961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP1 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1027422173997897262797633181212107405148961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1027422173997897262797633181212107405148961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1027422173997897262797633181212107405148961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP1 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 1 q11EdgeS002G017082F03AtanP1 q11EdgeS002G017082F03AtanP2 q11EdgeS002G017082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b9359d93b1dbdf7 : q11EdgeS002G017082F03AtanP3 = N3.frac (1041413976130762390277583117354927432368853916622795343596693041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP3_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP3 = N3.frac (1041413976130762390277583117354927432368853916622795343596693041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9359d93b1dbdf7
  have hBridge2 : q11EdgeS002G017082F03AtanP2 = N3.frac (1027422173997897262797633181212107405148961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e37d112ab90077a9
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1027422173997897262797633181212107405148961 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1041413976130762390277583117354927432368853916622795343596693041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP2 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1041413976130762390277583117354927432368853916622795343596693041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1041413976130762390277583117354927432368853916622795343596693041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1041413976130762390277583117354927432368853916622795343596693041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP2 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 2 q11EdgeS002G017082F03AtanP2 q11EdgeS002G017082F03AtanP3 q11EdgeS002G017082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e7cdf5ae47620e1 : q11EdgeS002G017082F03AtanP4 = N3.frac (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP4_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP4 = N3.frac (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e7cdf5ae47620e1
  have hBridge2 : q11EdgeS002G017082F03AtanP3 = N3.frac (1041413976130762390277583117354927432368853916622795343596693041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9359d93b1dbdf7
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1041413976130762390277583117354927432368853916622795343596693041 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP3 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP3 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 3 q11EdgeS002G017082F03AtanP3 q11EdgeS002G017082F03AtanP4 q11EdgeS002G017082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4e1a8acc1fc6488 : q11EdgeS002G017082F03AtanP5 = N3.frac (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP5_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP5 = N3.frac (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4e1a8acc1fc6488
  have hBridge2 : q11EdgeS002G017082F03AtanP4 = N3.frac (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e7cdf5ae47620e1
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1055596323622565478344391631694700908075116132091198337699796633868907487334599379521 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP4 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP4 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 4 q11EdgeS002G017082F03AtanP4 q11EdgeS002G017082F03AtanP5 q11EdgeS002G017082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1152df18465606af : q11EdgeS002G017082F03AtanP6 = N3.frac (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanP6_exact : (q11EdgeS002G017082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G017082F03AtanP6 = N3.frac (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1152df18465606af
  have hBridge2 : q11EdgeS002G017082F03AtanP5 = N3.frac (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4e1a8acc1fc6488
  have hBridge3 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31837373591 : Int) * (31837373591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1013618357172904235281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F03AtanDown ^ 2) = (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanDown) := pow_two q11EdgeS002G017082F03AtanDown
  have hBridge10 : (q11EdgeS002G017082F03AtanDown ^ 2) = N3.frac (1013618357172904235281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1069971811388062183385756005591418861082855308965219665744894255187214290225416325823819565685575597080401 : Int) * (1013618357172904235281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F03AtanP5 * (q11EdgeS002G017082F03AtanDown ^ 2)) = N3.frac (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F03AtanP5 * (q11EdgeS002G017082F03AtanDown ^ 2)) = q11EdgeS002G017082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F03AtanDown ^ 2) 5 q11EdgeS002G017082F03AtanP5 q11EdgeS002G017082F03AtanP6 q11EdgeS002G017082F03AtanP5_exact hBridge19
def q11EdgeS002G017082F03AtanSeries : QI := ⟨((4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Rat) / (45045 * 2 ^ 520)), ((4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G017082F03AtanShifted : QI := ⟨((4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Rat) / (45045 * 2 ^ 520)), ((4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G017082F03AtanPositive : QI := ⟨((4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G017082F03AtanValue : QI := ⟨((52977510815 : Rat) / 34359738368), ((847640173041 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ecee643ee4de5761 : q11EdgeS002G017082F03AtanSeries.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_524dd63eed4f1c2f : q11EdgeS002G017082F03AtanSeries.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanSeries_exact : atser q11EdgeS002G017082F03AtanRatio = q11EdgeS002G017082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082F03AtanRatio q11EdgeS002G017082F03AtanDown q11EdgeS002G017082F03AtanUp q11EdgeS002G017082F03AtanH0 q11EdgeS002G017082F03AtanP6 q11EdgeS002G017082F03AtanSeries
    q11EdgeS002G017082F03AtanDown_exact q11EdgeS002G017082F03AtanUp_exact q11EdgeS002G017082F03AtanH0_exact q11EdgeS002G017082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03AtanDown = N3.frac (31837373591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F03AtanUp = N3.frac (3979671699) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G017082F03AtanH0 = N3.frac (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c500f6de1545941
  have hBridge7 : q11EdgeS002G017082F03AtanP6 = N3.frac (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1152df18465606af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31837373591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31837373591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31837373591 : Int) * (8944996422420448835169527000598921962072145921291358300132337508078719229948600255893186528606844203931507255112697736238933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (284785192870758278043193010936829559258345642191219855361151933984804164760669422074389578902704507680100387456749902636498889160218403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) = N3.frac (284785192870758278043193010936829559258345642191219855361151933984804164760669422074389578902704507680100387456749902636498889160218403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31837373591 : Int) * (1084543069680484137557581958541246124844452477453344396513031185813406248688563010162617462561086969651320055626658711177827681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) = N3.frac (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat)) = N3.frac (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((284785192870758278043193010936829559258345642191219855361151933984804164760669422074389578902704507680100387456749902636498889160218403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) - ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat))) = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((284785192870758278043193010936829559258345642191219855361151933984804164760669422074389578902704507680100387456749902636498889160218403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34529002884947518489170171088679126259353860288527629824171811562575153955751634363490781817977781511831155617296835006823067515818172471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4475694245170092106581814888705475877103816654148470221327745505037586293923791214107740081855611602571294552313095358874112199263052047781086463154551636052079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) + ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat))) = N3.frac (4475694245170092106581814888705475877103816654148470221327745505037586293923791214107740081855611602571294552313095358874112199263052047781086463154551636052079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3979671699 : Int) * 1099511627776 - (31837373591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082F03AtanUp - q11EdgeS002G017082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4475694245170092106581814888705475877103816654148470221327745505037586293923791214107740081855611602571294552313095358874112199263052047781086463154551636052079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) + ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F03AtanUp - q11EdgeS002G017082F03AtanDown)) = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082F03AtanSeries.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecee643ee4de5761
  have hBridge52 : q11EdgeS002G017082F03AtanSeries.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_524dd63eed4f1c2f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) - ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat))) = q11EdgeS002G017082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanH0) + ((q11EdgeS002G017082F03AtanDown * q11EdgeS002G017082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F03AtanUp - q11EdgeS002G017082F03AtanDown)) = q11EdgeS002G017082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bbe207fb380cba90 : q11EdgeS002G017082F03AtanShifted.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1469b18a5b8de45 : q11EdgeS002G017082F03AtanShifted.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanShifted_exact : atanS q11EdgeS002G017082F03AtanReduced = q11EdgeS002G017082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082F03AtanReduced q11EdgeS002G017082F03AtanRatio q11EdgeS002G017082F03AtanIndex q11EdgeS002G017082F03AtanSeries q11EdgeS002G017082F03AtanShifted
    q11EdgeS002G017082F03AtanIndex_exact q11EdgeS002G017082F03AtanRatio_exact q11EdgeS002G017082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03AtanSeries.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecee643ee4de5761
  have hBridge5 : q11EdgeS002G017082F03AtanSeries.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_524dd63eed4f1c2f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082F03AtanSeries.lo) = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082F03AtanSeries.hi) = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082F03AtanShifted.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe207fb380cba90
  have hBridge17 : q11EdgeS002G017082F03AtanShifted.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1469b18a5b8de45
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082F03AtanSeries.lo) = q11EdgeS002G017082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082F03AtanSeries.hi) = q11EdgeS002G017082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0e511089d65f095 : q11EdgeS002G017082F03AtanPositive.lo = N3.frac (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0685a99067895c15 : q11EdgeS002G017082F03AtanPositive.hi = N3.frac (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F03AtanPositive_exact : atanP q11EdgeS002G017082F03AtanMagnitude = q11EdgeS002G017082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082F03AtanMagnitude q11EdgeS002G017082F03AtanReduced q11EdgeS002G017082F03AtanShifted q11EdgeS002G017082F03AtanPositive
    q11EdgeS002G017082F03AtanReduced_exact q11EdgeS002G017082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03AtanMagnitude = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (1851625965409999654989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1798010427272499654988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082F03AtanShifted.lo = N3.frac (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe207fb380cba90
  have hBridge24 : q11EdgeS002G017082F03AtanShifted.hi = N3.frac (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1469b18a5b8de45
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4475694245310711270030798758768059924319849830390915824664089130528037019170116084082876424213930790983789548153989762986475960591377501845560003966173477029999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F03AtanShifted.hi) = N3.frac (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4475694245170092106342528898712789573973867368503923876350423253238089819242280559979094264942252776432303434314509332997122290835184981183802605269931700828049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F03AtanShifted.lo) = N3.frac (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082F03AtanPositive.lo = N3.frac (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0e511089d65f095
  have hBridge46 : q11EdgeS002G017082F03AtanPositive.hi = N3.frac (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0685a99067895c15
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F03AtanShifted.hi) = q11EdgeS002G017082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F03AtanShifted.lo) = q11EdgeS002G017082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082F03AtanValue_exact : atanI q11EdgeS002G017082F03AtanArgument = q11EdgeS002G017082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082F03AtanArgument q11EdgeS002G017082F03AtanMagnitude q11EdgeS002G017082F03AtanPositive q11EdgeS002G017082F03AtanValue
    q11EdgeS002G017082F03AtanMagnitude_exact q11EdgeS002G017082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03AtanArgument = N3.frac (1851625965409999654989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (1851625965409999654989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851625965409999654989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F03AtanPositive.lo = N3.frac (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0e511089d65f095
  have hBridge10 : q11EdgeS002G017082F03AtanPositive.hi = N3.frac (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0685a99067895c15
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695280346080 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 792038827461379349786909566203659456618657705520540909326957793688087919384275271557267499442940442896672515108275264711630829883831824392959476228726339520112748749737951232 rfl
  have hInt13 : (4546907502695297794693041930400043880451441184856871078471628251632740498189805242858397283133309173655341088234353223805552084688332804010208748704839858239593304289446780557 : Int) * 1099511627776 < ((1695280346080 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2156958771192254860907973031668324619613315113759656159518539399829719017796696034937070526733466612280561298622243603260572996538356326208784194276542498879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G017082F03AtanPositive.lo) = N3.frac (1695280346080) 1099511627776 := root129_rdn_cert (1695280346080 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695280346082 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 792038848691856024654192711115510065796178496762194594897920881442765014120271499579884078475010470270360421333541662663769472036095503255003398537487050425878453218101428223 rfl
  have hInt17 : (4546907502697979892403867505018511757589090373196553568667730778488730625378359425681603500727685672005887693561453376413693687216385432694967179158519131210809381955937968499 : Int) * 1099511627776 ≤ (1695280346082 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2156958749961778186040689886756474010435794322518002473947576312075041923060699806914453947701396584906873392396977205308434354386092647346740271967781787974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G017082F03AtanPositive.hi) = N3.frac (1695280346082) 1099511627776 := root129_rup_cert (1695280346082 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082F03AtanValue.lo = N3.frac (52977510815) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G017082F03AtanValue.hi = N3.frac (847640173041) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695280346080 : Int) * 34359738368 = (52977510815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082F03AtanPositive.lo) = q11EdgeS002G017082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695280346082 : Int) * 549755813888 = (847640173041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082F03AtanPositive.hi) = q11EdgeS002G017082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082F03 : EV := ⟨⟨((1325950876533 : Rat) / 274877906944), ((5303803506139 : Rat) / 1099511627776)⟩, ⟨((975286884255 : Rat) / 549755813888), ((1950573768511 : Rat) / 1099511627776)⟩, ⟨((52977510815 : Rat) / 34359738368), ((847640173041 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082F03AtU_exact : edge q11EdgeS002G017082F03U q11EdgeS002G017082Y = q11EdgeS002G017082F03 := by
  refine q11Edge082_exact q11EdgeS002G017082F03U q11EdgeS002G017082Y q11EdgeS002G017082F03LogArgument q11EdgeS002G017082F03AtanArgument q11EdgeS002G017082F03LogValue q11EdgeS002G017082F03AtanValue q11EdgeS002G017082F03
    q11EdgeS002G017082F03LogArgument_exact q11EdgeS002G017082F03AtanArgument_exact q11EdgeS002G017082F03LogValue_exact q11EdgeS002G017082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F03U = N3.frac (1851625965409999654989) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (1851625965409999654989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1851625965409999654989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082F03LogValue.lo = N3.frac (975286884255) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G017082F03LogValue.hi = N3.frac (1950573768511) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975286884255 : Int) * (549755813888 : Int) = (975286884255 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) = N3.frac (975286884255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950573768511 : Int) * (1099511627776 : Int) = (1950573768511 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) = N3.frac (1950573768511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082F03AtanValue.lo = N3.frac (52977510815) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G017082F03AtanValue.hi = N3.frac (847640173041) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975286884255 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425531070367 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) - (1 : Rat)) = N3.frac (425531070367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1851625965409999654989 : Int) * (425531070367 : Int) * (172763031844284463532830883840000 : Int) = (787924378980246871192569881610963 : Int) * 314254124249208805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) - (1 : Rat))) = N3.frac (787924378980246871192569881610963) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67485559314173618567512064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (52977510815 : Int) * (67485559314173618567512064 : Int) = (17752610947071570044140625 : Int) * 62850824849841761 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.lo) = N3.frac (17752610947071570044140625) (67485559314173618567512064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67485559314173618567512064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787924378980246871192569881610963 : Int) * 67485559314173618567512064 + (17752610947071570044140625 : Int) * 172763031844284463532830883840000) * (172763031844284463532830883840000 : Int) = (833371063004750090505569881610963 : Int) * 172763031844284463532830883840000 * 67485559314173618567512064 := rfl
  have hBridge57 : ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.lo)) = N3.frac (833371063004750090505569881610963) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950573768511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (851062140735 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) - (1 : Rat)) = N3.frac (851062140735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1851625965409999654989 : Int) * (851062140735 : Int) * (69105212737713785413132353536000 : Int) = (315169751592469073670109952575383 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) - (1 : Rat))) = N3.frac (315169751592469073670109952575383) (69105212737713785413132353536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (847640173041 : Int) * (1079768949026777897080193024 : Int) = (284041775153480217819609375 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.hi) = N3.frac (284041775153480217819609375) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69105212737713785413132353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((315169751592469073670109952575383 : Int) * 1079768949026777897080193024 + (284041775153480217819609375 : Int) * 69105212737713785413132353536000) * (69105212737713785413132353536000 : Int) = (333348425202291807610564952575383 : Int) * 69105212737713785413132353536000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.hi)) = N3.frac (333348425202291807610564952575383) (69105212737713785413132353536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172763031844284463532830883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5303803506132 : Int) * 172763031844284463532830883840000 ≤ (833371063004750090505569881610963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57921681659326322585117590028288 rfl
  have hInt80 : (833371063004750090505569881610963 : Int) * 1099511627776 < ((5303803506132 : Int)+1) * 172763031844284463532830883840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114841350184958140947713293811711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.lo))) = N3.frac (5303803506132) 1099511627776 := root129_rdn_cert (5303803506132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69105212737713785413132353536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5303803506139 : Int)-1) * 69105212737713785413132353536000 < (333348425202291807610564952575383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39294615134158587855043672670207 rfl
  have hInt84 : (333348425202291807610564952575383 : Int) * 1099511627776 ≤ (5303803506139 : Int) * 69105212737713785413132353536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29810597603555197558088680865792 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.hi))) = N3.frac (5303803506139) 1099511627776 := root129_rup_cert (5303803506139 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082F03.g.lo = N3.frac (1325950876533) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5303803506132 : Int) * 274877906944 = (1325950876533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.lo))) = q11EdgeS002G017082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082F03.g.hi = N3.frac (5303803506139) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5303803506139 : Int) * 1099511627776 = (5303803506139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F03AtanValue.hi))) = q11EdgeS002G017082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082F03.l.lo = N3.frac (975286884255) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975286884255 : Int) * 549755813888 = (975286884255 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.lo) = q11EdgeS002G017082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082F03.l.hi = N3.frac (1950573768511) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950573768511 : Int) * 1099511627776 = (1950573768511 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F03LogValue.hi) = q11EdgeS002G017082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082F03.a.lo = N3.frac (52977510815) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52977510815 : Int) * 34359738368 = (52977510815 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G017082F03AtanValue.lo = q11EdgeS002G017082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082F03.a.hi = N3.frac (847640173041) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847640173041 : Int) * 549755813888 = (847640173041 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082F03AtanValue.hi = q11EdgeS002G017082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082F03_exact : edge (q11EdgeS002G017082X + frequencyEdge 3) q11EdgeS002G017082Y = q11EdgeS002G017082F03 := by
  rw [q11EdgeS002G017082F03U_exact]
  exact q11EdgeS002G017082F03AtU_exact

end Li2Lean.P0.Q11Data
end
