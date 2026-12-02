/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082P08U : Rat := ((359306612805559811111 : Rat) / 313977208394829445000)
def q11EdgeS002G009082P08LogArgument : Rat := ((131522063425593569050139591141189999054321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082P08AtanArgument : Rat := ((359306612805559811111 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082P08U_exact : q11EdgeS002G009082X - pinnedEdge 8 = q11EdgeS002G009082P08U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (40 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (359306612805559811111 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 8) = N3.frac (359306612805559811111) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P08U = N3.frac (359306612805559811111) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (359306612805559811111 : Int) * 313977208394829445000 = (359306612805559811111 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 8) = q11EdgeS002G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P08LogArgument_exact : q11EdgeS002G009082P08U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P08LogArgument := by
  have hBridge1 : q11EdgeS002G009082P08U = N3.frac (359306612805559811111) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359306612805559811111 : Int) * (359306612805559811111 : Int) * (98581687391410157710469410639008025000000 : Int) = (129101242005804477636233341141189999054321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082P08U * q11EdgeS002G009082P08U) = N3.frac (129101242005804477636233341141189999054321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08U ^ 2) = (q11EdgeS002G009082P08U * q11EdgeS002G009082P08U) := pow_two q11EdgeS002G009082P08U
  have hBridge8 : (q11EdgeS002G009082P08U ^ 2) = N3.frac (129101242005804477636233341141189999054321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((129101242005804477636233341141189999054321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P08U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P08LogArgument = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 = (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P08U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P08AtanArgument_exact : q11EdgeS002G009082P08U / q11EdgeS002G009082Y = q11EdgeS002G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P08U = N3.frac (359306612805559811111) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359306612805559811111 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (359306612805559811111 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P08U / q11EdgeS002G009082Y) = N3.frac (359306612805559811111) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P08AtanArgument = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (359306612805559811111 : Int) * 49201843662500000000 = (359306612805559811111 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P08U / q11EdgeS002G009082Y) = q11EdgeS002G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P08LogK : Int := 1
def q11EdgeS002G009082P08LogDown : Rat := ((733452844397 : Rat) / 1099511627776)
def q11EdgeS002G009082P08LogUp : Rat := ((366726422199 : Rat) / 549755813888)
def q11EdgeS002G009082P08LogY : Rat := ((-366058783379 : Rat) / 1832964472173)
theorem q11EdgeS002G009082P08LogK_exact : logRed q11EdgeS002G009082P08LogArgument = q11EdgeS002G009082P08LogK := by
  have hBridge1 : q11EdgeS002G009082P08LogArgument = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-47831813399812203997302275100424445399919 : Int) * 131522063425593569050139591141189999054321 + (63814476726834900496345542001857827372026 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P08LogArgument.num = (131522063425593569050139591141189999054321 : Int) ∧ q11EdgeS002G009082P08LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (-47831813399812203997302275100424445399919) (63814476726834900496345542001857827372026) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131522063425593569050139591141189999054321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131522063425593569050139591141189999054321 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131522063425593569050139591141189999054321 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131522063425593569050139591141189999054321 : Int) * 1 * (98581687391410157710469410639008025000000 : Int) = (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt41 : (4 : Int) * 98581687391410157710469410639008025000000 < (131522063425593569050139591141189999054321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239440711140076308541130867537897162962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131522063425593569050139591141189999054321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G009082P08LogDown_exact : rdn (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK) = q11EdgeS002G009082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogArgument = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131522063425593569050139591141189999054321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK) = N3.frac (131522063425593569050139591141189999054321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197163374782820315420938821278016050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733452844397 : Int) * 197163374782820315420938821278016050000000 ≤ (131522063425593569050139591141189999054321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161397290072135177191626704389811506420096 rfl
  have hInt18 : (131522063425593569050139591141189999054321 : Int) * 1099511627776 < ((733452844397 : Int)+1) * 197163374782820315420938821278016050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35766084710685138229312116888204543579903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK)) = N3.frac (733452844397) 1099511627776 := root129_rdn_cert (733452844397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P08LogDown = N3.frac (733452844397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733452844397 : Int) * 1099511627776 = (733452844397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK)) = q11EdgeS002G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P08LogUp_exact : rup (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK) = q11EdgeS002G009082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogArgument = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131522063425593569050139591141189999054321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (131522063425593569050139591141189999054321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK) = N3.frac (131522063425593569050139591141189999054321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197163374782820315420938821278016050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733452844398 : Int)-1) * 197163374782820315420938821278016050000000 < (131522063425593569050139591141189999054321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161397290072135177191626704389811506420095 rfl
  have hInt18 : (131522063425593569050139591141189999054321 : Int) * 1099511627776 ≤ (733452844398 : Int) * 197163374782820315420938821278016050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35766084710685138229312116888204543579904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK)) = N3.frac (733452844398) 1099511627776 := root129_rup_cert (733452844398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P08LogUp = N3.frac (366726422199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733452844398 : Int) * 549755813888 = (366726422199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P08LogArgument / pow2z q11EdgeS002G009082P08LogK)) = q11EdgeS002G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P08LogY_exact : logCoordinate q11EdgeS002G009082P08LogDown = q11EdgeS002G009082P08LogY := by
  have hBridge1 : q11EdgeS002G009082P08LogDown = N3.frac (733452844397) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733452844397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366058783379 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P08LogDown - (1 : Rat)) = N3.frac (-366058783379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733452844397 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832964472173 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P08LogDown + (1 : Rat)) = N3.frac (1832964472173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366058783379 : Int) * 1099511627776 * (1832964472173 : Int) = (-366058783379 : Int) * 1099511627776 * (1832964472173 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P08LogDown - (1 : Rat)) / (q11EdgeS002G009082P08LogDown + (1 : Rat))) = N3.frac (-366058783379) (1832964472173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P08LogDown = ((q11EdgeS002G009082P08LogDown - (1 : Rat)) / (q11EdgeS002G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P08LogDown = N3.frac (-366058783379) (1832964472173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt23 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366058783379 : Int) * 1832964472173 = (-366058783379 : Int) * 1832964472173 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P08LogDown = q11EdgeS002G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P08LogH0 : Rat := ((18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692 : Rat) / 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985)
def q11EdgeS002G009082P08LogH1 : Rat := ((1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427 : Rat) / 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465)
def q11EdgeS002G009082P08LogH2 : Rat := ((334008098582155932079843804869746097580863794254097769102519242090880503392 : Rat) / 1622342343427559480706200597881532178263204213727700443828031503601621401585)
def q11EdgeS002G009082P08LogH3 : Rat := ((14238356338813984359041190725106782757537596180015 : Rat) / 96574930590498143085813185552131937022880654995573)
def q11EdgeS002G009082P08LogH4 : Rat := ((471152316231272990428148 : Rat) / 4106371813192543267195691)
def q11EdgeS002G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P08LogP1 : Rat := ((133999032888913646657641 : Rat) / 3359758756248444491341929)
def q11EdgeS002G009082P08LogP2 : Rat := ((17955740815164161157595330021209434570663684881 : Rat) / 11287978900188094646393748960638797833843193441041)
def q11EdgeS002G009082P08LogP3 : Rat := ((2406051904035991562656791599117623211304955615892329719850622514825721 : Rat) / 37924885950254637211313780210217635336022955645582607777798139045232708089)
def q11EdgeS002G009082P08LogP4 : Rat := ((322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161 : Rat) / 127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681)
def q11EdgeS002G009082P08LogP5 : Rat := ((43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201 : Rat) / 428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649)
def q11EdgeS002G009082P08LogP6 : Rat := ((5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841 : Rat) / 1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921)
theorem q11EdgeS002G009082P08LogH6_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 6 0 = q11EdgeS002G009082P08LogH6 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P08LogH5_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 5 1 = q11EdgeS002G009082P08LogH5 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359758756248444491341929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH6)) = q11EdgeS002G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 5 0 q11EdgeS002G009082P08LogH6 q11EdgeS002G009082P08LogH5 q11EdgeS002G009082P08LogH6_exact hBridge32
theorem q11EdgeS002G009082P08LogH4_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 4 2 = q11EdgeS002G009082P08LogH4 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH4 = N3.frac (471152316231272990428148) (4106371813192543267195691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36957346318732889404761219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (1 : Int) * (36957346318732889404761219 : Int) = (133999032888913646657641 : Int) * 3359758756248444491341929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH5) = N3.frac (133999032888913646657641) (36957346318732889404761219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36957346318732889404761219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4106371813192543267195691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36957346318732889404761219 + (133999032888913646657641 : Int) * 9) * (4106371813192543267195691 : Int) = (471152316231272990428148 : Int) * 9 * 36957346318732889404761219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH5)) = N3.frac (471152316231272990428148) (4106371813192543267195691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4106371813192543267195691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4106371813192543267195691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471152316231272990428148 : Int) * 4106371813192543267195691 = (471152316231272990428148 : Int) * 4106371813192543267195691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH5)) = q11EdgeS002G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 4 1 q11EdgeS002G009082P08LogH5 q11EdgeS002G009082P08LogH4 q11EdgeS002G009082P08LogH5_exact hBridge32
theorem q11EdgeS002G009082P08LogH3_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 3 3 = q11EdgeS002G009082P08LogH3 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH3 = N3.frac (14238356338813984359041190725106782757537596180015) (96574930590498143085813185552131937022880654995573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH4 = N3.frac (471152316231272990428148) (4106371813192543267195691) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4106371813192543267195691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13796418655785449012259026507447419574697236427939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (471152316231272990428148 : Int) * (13796418655785449012259026507447419574697236427939 : Int) = (63133954718362192397452031094194740405765678868 : Int) * 3359758756248444491341929 * 4106371813192543267195691 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH4) = N3.frac (63133954718362192397452031094194740405765678868) (13796418655785449012259026507447419574697236427939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13796418655785449012259026507447419574697236427939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96574930590498143085813185552131937022880654995573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13796418655785449012259026507447419574697236427939 + (63133954718362192397452031094194740405765678868 : Int) * 7) * (96574930590498143085813185552131937022880654995573 : Int) = (14238356338813984359041190725106782757537596180015 : Int) * 7 * 13796418655785449012259026507447419574697236427939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH4)) = N3.frac (14238356338813984359041190725106782757537596180015) (96574930590498143085813185552131937022880654995573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96574930590498143085813185552131937022880654995573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96574930590498143085813185552131937022880654995573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14238356338813984359041190725106782757537596180015 : Int) * 96574930590498143085813185552131937022880654995573 = (14238356338813984359041190725106782757537596180015 : Int) * 96574930590498143085813185552131937022880654995573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH4)) = q11EdgeS002G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 3 2 q11EdgeS002G009082P08LogH4 q11EdgeS002G009082P08LogH3 q11EdgeS002G009082P08LogH4_exact hBridge32
theorem q11EdgeS002G009082P08LogH2_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 2 4 = q11EdgeS002G009082P08LogH2 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH2 = N3.frac (334008098582155932079843804869746097580863794254097769102519242090880503392) (1622342343427559480706200597881532178263204213727700443828031503601621401585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH3 = N3.frac (14238356338813984359041190725106782757537596180015) (96574930590498143085813185552131937022880654995573) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96574930590498143085813185552131937022880654995573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324468468685511896141240119576306435652640842745540088765606300720324280317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (14238356338813984359041190725106782757537596180015 : Int) * (324468468685511896141240119576306435652640842745540088765606300720324280317 : Int) = (1907925979328807187720737058687932385644590301711536067382588274111244615 : Int) * 3359758756248444491341929 * 96574930590498143085813185552131937022880654995573 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH3) = N3.frac (1907925979328807187720737058687932385644590301711536067382588274111244615) (324468468685511896141240119576306435652640842745540088765606300720324280317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324468468685511896141240119576306435652640842745540088765606300720324280317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1622342343427559480706200597881532178263204213727700443828031503601621401585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324468468685511896141240119576306435652640842745540088765606300720324280317 + (1907925979328807187720737058687932385644590301711536067382588274111244615 : Int) * 5) * (1622342343427559480706200597881532178263204213727700443828031503601621401585 : Int) = (334008098582155932079843804869746097580863794254097769102519242090880503392 : Int) * 5 * 324468468685511896141240119576306435652640842745540088765606300720324280317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH3)) = N3.frac (334008098582155932079843804869746097580863794254097769102519242090880503392) (1622342343427559480706200597881532178263204213727700443828031503601621401585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1622342343427559480706200597881532178263204213727700443828031503601621401585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1622342343427559480706200597881532178263204213727700443828031503601621401585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334008098582155932079843804869746097580863794254097769102519242090880503392 : Int) * 1622342343427559480706200597881532178263204213727700443828031503601621401585 = (334008098582155932079843804869746097580863794254097769102519242090880503392 : Int) * 1622342343427559480706200597881532178263204213727700443828031503601621401585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH3)) = q11EdgeS002G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 2 3 q11EdgeS002G009082P08LogH3 q11EdgeS002G009082P08LogH2 q11EdgeS002G009082P08LogH3_exact hBridge32
theorem q11EdgeS002G009082P08LogH1_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 1 5 = q11EdgeS002G009082P08LogH1 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH1 = N3.frac (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427) (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH2 = N3.frac (334008098582155932079843804869746097580863794254097769102519242090880503392) (1622342343427559480706200597881532178263204213727700443828031503601621401585) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1622342343427559480706200597881532178263204213727700443828031503601621401585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (334008098582155932079843804869746097580863794254097769102519242090880503392 : Int) * (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) = (44756762187073824295605896649032792187812408527118371632077832091997281724711825052386832363218272 : Int) * 3359758756248444491341929 * 1622342343427559480706200597881532178263204213727700443828031503601621401585 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH2) = N3.frac (44756762187073824295605896649032792187812408527118371632077832091997281724711825052386832363218272) (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 + (44756762187073824295605896649032792187812408527118371632077832091997281724711825052386832363218272 : Int) * 3) * (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) = (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427 : Int) * 3 * 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH2)) = N3.frac (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427) (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427 : Int) * 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 = (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427 : Int) * 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH2)) = q11EdgeS002G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 1 4 q11EdgeS002G009082P08LogH2 q11EdgeS002G009082P08LogH1 q11EdgeS002G009082P08LogH2_exact hBridge32
theorem q11EdgeS002G009082P08LogH0_exact : hsum (q11EdgeS002G009082P08LogY ^ 2) 0 6 = q11EdgeS002G009082P08LogH0 := by
  have hBridge1 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt2 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge6 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge8 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P08LogH0 = N3.frac (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692) (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P08LogH1 = N3.frac (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427) (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465) := rfl
  have hInt19 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133999032888913646657641 : Int) * (1861649726841528502731873772624709825647317953276949843960847133902804382816091994434550406515737427 : Int) * (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) = (249459262974675084252384794663999737618327379646201013420503521508324448761161284817985401192100773522789140504644919229707 : Int) * 3359758756248444491341929 * 5450678893963364035308803627927031100378516634249494416986307905432421303274140508146490722457557465 := rfl
  have hBridge23 : ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH1) = N3.frac (249459262974675084252384794663999737618327379646201013420503521508324448761161284817985401192100773522789140504644919229707) (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 + (249459262974675084252384794663999737618327379646201013420503521508324448761161284817985401192100773522789140504644919229707 : Int) * 1) * (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) = (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692 : Int) * 1 * 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH1)) = N3.frac (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692) (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692 : Int) * 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 = (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692 : Int) * 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P08LogY ^ 2) * q11EdgeS002G009082P08LogH1)) = q11EdgeS002G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 0 5 q11EdgeS002G009082P08LogH1 q11EdgeS002G009082P08LogH0 q11EdgeS002G009082P08LogH1_exact hBridge32
theorem q11EdgeS002G009082P08LogP0_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P08LogP0 := by
  have hBridge1 : q11EdgeS002G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P08LogP1_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P08LogP1 := by
  have hBridge1 : q11EdgeS002G009082P08LogP1 = N3.frac (133999032888913646657641) (3359758756248444491341929) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133999032888913646657641 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP0 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133999032888913646657641 : Int) * 3359758756248444491341929 = (133999032888913646657641 : Int) * 3359758756248444491341929 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP0 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 0 q11EdgeS002G009082P08LogP0 q11EdgeS002G009082P08LogP1 q11EdgeS002G009082P08LogP0_exact hBridge19
theorem q11EdgeS002G009082P08LogP2_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P08LogP2 := by
  have hBridge1 : q11EdgeS002G009082P08LogP2 = N3.frac (17955740815164161157595330021209434570663684881) (11287978900188094646393748960638797833843193441041) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP1 = N3.frac (133999032888913646657641) (3359758756248444491341929) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11287978900188094646393748960638797833843193441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133999032888913646657641 : Int) * (133999032888913646657641 : Int) * (11287978900188094646393748960638797833843193441041 : Int) = (17955740815164161157595330021209434570663684881 : Int) * 3359758756248444491341929 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP1 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (17955740815164161157595330021209434570663684881) (11287978900188094646393748960638797833843193441041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11287978900188094646393748960638797833843193441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11287978900188094646393748960638797833843193441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17955740815164161157595330021209434570663684881 : Int) * 11287978900188094646393748960638797833843193441041 = (17955740815164161157595330021209434570663684881 : Int) * 11287978900188094646393748960638797833843193441041 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP1 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 1 q11EdgeS002G009082P08LogP1 q11EdgeS002G009082P08LogP2 q11EdgeS002G009082P08LogP1_exact hBridge19
theorem q11EdgeS002G009082P08LogP3_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P08LogP3 := by
  have hBridge1 : q11EdgeS002G009082P08LogP3 = N3.frac (2406051904035991562656791599117623211304955615892329719850622514825721) (37924885950254637211313780210217635336022955645582607777798139045232708089) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP2 = N3.frac (17955740815164161157595330021209434570663684881) (11287978900188094646393748960638797833843193441041) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (11287978900188094646393748960638797833843193441041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37924885950254637211313780210217635336022955645582607777798139045232708089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17955740815164161157595330021209434570663684881 : Int) * (133999032888913646657641 : Int) * (37924885950254637211313780210217635336022955645582607777798139045232708089 : Int) = (2406051904035991562656791599117623211304955615892329719850622514825721 : Int) * 11287978900188094646393748960638797833843193441041 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP2 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (2406051904035991562656791599117623211304955615892329719850622514825721) (37924885950254637211313780210217635336022955645582607777798139045232708089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37924885950254637211313780210217635336022955645582607777798139045232708089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37924885950254637211313780210217635336022955645582607777798139045232708089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2406051904035991562656791599117623211304955615892329719850622514825721 : Int) * 37924885950254637211313780210217635336022955645582607777798139045232708089 = (2406051904035991562656791599117623211304955615892329719850622514825721 : Int) * 37924885950254637211313780210217635336022955645582607777798139045232708089 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP2 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 2 q11EdgeS002G009082P08LogP2 q11EdgeS002G009082P08LogP3 q11EdgeS002G009082P08LogP2_exact hBridge19
theorem q11EdgeS002G009082P08LogP4_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P08LogP4 := by
  have hBridge1 : q11EdgeS002G009082P08LogP4 = N3.frac (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161) (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP3 = N3.frac (2406051904035991562656791599117623211304955615892329719850622514825721) (37924885950254637211313780210217635336022955645582607777798139045232708089) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (37924885950254637211313780210217635336022955645582607777798139045232708089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2406051904035991562656791599117623211304955615892329719850622514825721 : Int) * (133999032888913646657641 : Int) * (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 : Int) = (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161 : Int) * 37924885950254637211313780210217635336022955645582607777798139045232708089 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP3 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161) (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161 : Int) * 127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 = (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161 : Int) * 127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP3 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 3 q11EdgeS002G009082P08LogP3 q11EdgeS002G009082P08LogP4 q11EdgeS002G009082P08LogP3_exact hBridge19
theorem q11EdgeS002G009082P08LogP5_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P08LogP5 := by
  have hBridge1 : q11EdgeS002G009082P08LogP5 = N3.frac (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201) (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP4 = N3.frac (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161) (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322408628221352134620371177916113158746587424983165359381643272481675307017775949961267984161 : Int) * (133999032888913646657641 : Int) * (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 : Int) = (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201 : Int) * 127418467651091626799426578315177350398458830411027142215264340646472186310304583307320562343163681 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP4 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201) (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201 : Int) * 428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 = (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201 : Int) * 428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP4 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 4 q11EdgeS002G009082P08LogP4 q11EdgeS002G009082P08LogP5 q11EdgeS002G009082P08LogP4_exact hBridge19
theorem q11EdgeS002G009082P08LogP6_exact : (q11EdgeS002G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P08LogP6 := by
  have hBridge1 : q11EdgeS002G009082P08LogP6 = N3.frac (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841) (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921) := rfl
  have hBridge2 : q11EdgeS002G009082P08LogP5 = N3.frac (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201) (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649) := rfl
  have hBridge3 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hInt4 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge8 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge10 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge9.trans hBridge8
  have hInt11 : (428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43202444376702497196393179028854149273107400157053166283873826064047405800845512795152384443826808244102999377624201 : Int) * (133999032888913646657641 : Int) * (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 : Int) = (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841 : Int) * 428095312398514262480801196313552434895389149270171547561709193900019689719395670800130076678938543531810716617166985280649 * 3359758756248444491341929 := rfl
  have hBridge15 : (q11EdgeS002G009082P08LogP5 * (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841) (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841 : Int) * 1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 = (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841 : Int) * 1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 := rfl
  have hBridge19 : (q11EdgeS002G009082P08LogP5 * (q11EdgeS002G009082P08LogY ^ 2)) = q11EdgeS002G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08LogY ^ 2) 5 q11EdgeS002G009082P08LogP5 q11EdgeS002G009082P08LogP6 q11EdgeS002G009082P08LogP5_exact hBridge19
def q11EdgeS002G009082P08LogPositive : QI := ⟨((39622152283 : Rat) / 137438953472), ((316977221949 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P08LogPositive_exact : logPos q11EdgeS002G009082P08LogArgument q11EdgeS002G009082P08LogK = q11EdgeS002G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P08LogArgument q11EdgeS002G009082P08LogK q11EdgeS002G009082P08LogDown q11EdgeS002G009082P08LogUp q11EdgeS002G009082P08LogY q11EdgeS002G009082P08LogH0 q11EdgeS002G009082P08LogP6 q11EdgeS002G009082P08LogPositive
    q11EdgeS002G009082P08LogDown_exact q11EdgeS002G009082P08LogUp_exact q11EdgeS002G009082P08LogY_exact q11EdgeS002G009082P08LogH0_exact q11EdgeS002G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08LogDown = N3.frac (733452844397) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P08LogUp = N3.frac (366726422199) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082P08LogY = N3.frac (-366058783379) (1832964472173) := rfl
  have hBridge7 : q11EdgeS002G009082P08LogH0 = N3.frac (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692) (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985) := rfl
  have hBridge8 : q11EdgeS002G009082P08LogP6 = N3.frac (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841) (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733452844397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733452844396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832964472173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832964472172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366058783379 : Int) * 1 < (0 : Int) * 1832964472173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366058783378 rfl
  have hBridge16 : q11EdgeS002G009082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P08LogY) = N3.frac (366058783379) (1832964472173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366058783379) (1832964472173))
  have hInt18 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366058783379 : Int) * (18562425404466674090375547081410409452587752098425761659115841260564722286757531646823549792457805135716914240239010400679692 : Int) * (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) = (-6794938860122512709873374257832628751600513916386188574087369376668411970777468797401318946913132098173191605733972273447735368192439268 : Int) * 1832964472173 * 18312966141491999006123162286746409714969424718779560645695337739056397837996370362005564391265704362194125099734365481449985 := rfl
  have hBridge22 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0) = N3.frac (-6794938860122512709873374257832628751600513916386188574087369376668411970777468797401318946913132098173191605733972273447735368192439268) (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6794938860122512709873374257832628751600513916386188574087369376668411970777468797401318946913132098173191605733972273447735368192439268 : Int) * (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) = (-13589877720245025419746748515665257503201027832772377148174738753336823941554937594802637893826264196346383211467944546895470736384878536 : Int) * 1 * 33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) = N3.frac (-13589877720245025419746748515665257503201027832772377148174738753336823941554937594802637893826264196346383211467944546895470736384878536) (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2636347254398813981829196510287964004964909868421156673469778475852950281557794626825506973063951756246961671805395804084363320849587354485309332136041594234333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366058783379 : Int) * (5789085764915220351717912843758801850582582935382592659876856306645877438079759349951368467717051742032001191729406570533231942447003169841 : Int) * (2636347254398813981829196510287964004964909868421156673469778475852950281557794626825506973063951756246961671805395804084363320849587354485309332136041594234333 : Int) = (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 1832964472173 * 1438296974339821576895467168381127348351013121631542132491219222568744559961881147662583573806620294372195753545956311760369395154890623064686031921 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) = N3.frac (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739) (2636347254398813981829196510287964004964909868421156673469778475852950281557794626825506973063951756246961671805395804084363320849587354485309332136041594234333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832964472173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366058783379 : Int) * (-366058783379 : Int) * (3359758756248444491341929 : Int) = (133999032888913646657641 : Int) * 1832964472173 * 1832964472173 := rfl
  have hBridge37 : (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) = N3.frac (133999032888913646657641) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P08LogY ^ 2) = (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogY) := pow_two q11EdgeS002G009082P08LogY
  have hBridge39 : (q11EdgeS002G009082P08LogY ^ 2) = N3.frac (133999032888913646657641) (3359758756248444491341929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359758756248444491341929 - (133999032888913646657641 : Int) * 1) * (3359758756248444491341929 : Int) = (3225759723359530844684288 : Int) * 1 * 3359758756248444491341929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2)) = N3.frac (3225759723359530844684288) (3359758756248444491341929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2636347254398813981829196510287964004964909868421156673469778475852950281557794626825506973063951756246961671805395804084363320849587354485309332136041594234333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359758756248444491341929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2531200424498667211706178503461586390518231722379603872769288578020880728036336022627129441102616837470510664515449774868311121742837458196306564447897990987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225759723359530844684288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 3359758756248444491341929 * (2531200424498667211706178503461586390518231722379603872769288578020880728036336022627129441102616837470510664515449774868311121742837458196306564447897990987776 : Int) = (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 2636347254398813981829196510287964004964909868421156673469778475852950281557794626825506973063951756246961671805395804084363320849587354485309332136041594234333 * (3225759723359530844684288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))) = N3.frac (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739) (2531200424498667211706178503461586390518231722379603872769288578020880728036336022627129441102616837470510664515449774868311121742837458196306564447897990987776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2531200424498667211706178503461586390518231722379603872769288578020880728036336022627129441102616837470510664515449774868311121742837458196306564447897990987776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * (1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 : Int) = (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 1 * 2531200424498667211706178503461586390518231722379603872769288578020880728036336022627129441102616837470510664515449774868311121742837458196306564447897990987776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2)))) = N3.frac (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739) (1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G009082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G009082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G009082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366726422199 : Int) * 1099511627776 - (733452844397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733452844397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733452844397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733452844397 : Int) = (1 : Int) * 1099511627776 * (733452844397 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) / q11EdgeS002G009082P08LogDown) = N3.frac (1) (733452844397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13589877720245025419746748515665257503201027832772377148174738753336823941554937594802637893826264196346383211467944546895470736384878536 : Int) * 1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 - (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405) * (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) = (-28181365956419227641443637868835314669522041180759582583610670972985303244036931380468616875087383469373789777786482883071516157794182371660967688460706020056453 : Int) * 33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 * 1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) = N3.frac (-28181365956419227641443637868835314669522041180759582583610670972985303244036931380468616875087383469373789777786482883071516157794182371660967688460706020056453) (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28181365956419227641443637868835314669522041180759582583610670972985303244036931380468616875087383469373789777786482883071516157794182371660967688460706020056453 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) * (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Int) = (1913760288200277281836743164496254410498604088145796643304116234451698175885872666314081254151128117604155679132062848490516039964916775362920467131068548366240514115431787403 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogK : Rat) * L2.lo)) = N3.frac (1913760288200277281836743164496254410498604088145796643304116234451698175885872666314081254151128117604155679132062848490516039964916775362920467131068548366240514115431787403) (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13589877720245025419746748515665257503201027832772377148174738753336823941554937594802637893826264196346383211467944546895470736384878536 : Int) * 1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 + (2119145691981553165029559648187505118746994051693518440969257567569993247169422113608297844108647398301026913529144686187043636140970928536552964872739 : Int) * 33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405) * (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) = (-28181365723313201523472789715583753368896478118590236897323642466366970811337674191832184378174620617422575964673522394865600677219382396154165549439879884055163 : Int) * 33567016317461902392961182755955752556701730956491236339677797803436477470201715364483350268125305847646218129596132207215042778223767405 * 1265600212249333605853089251730793195259115861189801936384644289010440364018168011313564720551308418735255332257724887434155560871418729098153282223948995493888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) = N3.frac (-28181365723313201523472789715583753368896478118590236897323642466366970811337674191832184378174620617422575964673522394865600677219382396154165549439879884055163) (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733452844397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28181365723313201523472789715583753368896478118590236897323642466366970811337674191832184378174620617422575964673522394865600677219382396154165549439879884055163 : Int) * 733452844397 + (1 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) * (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) = (-28181365723218296974113599771224738106921892923941593541473586352563582029719385349641071993214839286475430881895136651212862548933194281082501380643027068920443 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 * 733452844397 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) / q11EdgeS002G009082P08LogDown)) = N3.frac (-28181365723218296974113599771224738106921892923941593541473586352563582029719385349641071993214839286475430881895136651212862548933194281082501380643027068920443) (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28181365723218296974113599771224738106921892923941593541473586352563582029719385349641071993214839286475430881895136651212862548933194281082501380643027068920443 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840) * (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Int) = (1913760310440051095790109073050740676722708794496426704251185020384921930846762622475877738325240764042812004998921158702564823470848911840137651547420532508201462155661317237 : Int) * 69608011673713348321919908845193625739251372365439106501155435895574220020999240622246059630321963030439043274174868808878555847928030100398430522317194752163840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) / q11EdgeS002G009082P08LogDown)) + ((q11EdgeS002G009082P08LogK : Rat) * L2.hi)) = N3.frac (1913760310440051095790109073050740676722708794496426704251185020384921930846762622475877738325240764042812004998921158702564823470848911840137651547420532508201462155661317237) (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316977218264 : Int) * 6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 ≤ (1913760288200277281836743164496254410498604088145796643304116234451698175885872666314081254151128117604155679132062848490516039964916775362920467131068548366240514115431787403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6224808153848699914813941052136904257972733714159547146580768971570403185638621189527268538980520081698126149351269696342564095208919061885840908828554904577509328565701705728 rfl
  have hInt115 : (1913760288200277281836743164496254410498604088145796643304116234451698175885872666314081254151128117604155679132062848490516039964916775362920467131068548366240514115431787403 : Int) * 1099511627776 < ((316977218264 : Int)+1) * 6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413529141083984823528335410913330130307312020764684048979251083778395568195077142519818141462477186066827776179628284240489097685828681758723769584568679422490671434298294271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogK : Rat) * L2.lo))) = N3.frac (316977218264) 1099511627776 := root129_rdn_cert (316977218264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316977221949 : Int)-1) * 6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 < (1913760310440051095790109073050740676722708794496426704251185020384921930846762622475877738325240764042812004998921158702564823470848911840137651547420532508201462155661317237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3480121171763255730755808938575272722127989168401511700745827122874864979360099466772356673132771819716739405925630908902665001212684251612316230576092092914436809010196774911 rfl
  have hInt119 : (1913760310440051095790109073050740676722708794496426704251185020384921930846762622475877738325240764042812004998921158702564823470848911840137651547420532508201462155661317237 : Int) * 1099511627776 ≤ (316977221949 : Int) * 6638337294932684738342276463050234388280045734924231195560020055348798753833698332047086680442997267764953925530897980583053192894747743644564678413123584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3158216123169429007586467524474961666152056566522719494814192932473933774473598865274730007310225448048214519605267071680388191682063492032248447837031491085563190989803225088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) / q11EdgeS002G009082P08LogDown)) + ((q11EdgeS002G009082P08LogK : Rat) * L2.hi))) = N3.frac (316977221949) 1099511627776 := root129_rup_cert (316977221949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P08LogPositive.lo = N3.frac (39622152283) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G009082P08LogPositive.hi = N3.frac (316977221949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316977218264 : Int) * 137438953472 = (39622152283 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogK : Rat) * L2.lo))) = q11EdgeS002G009082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316977221949 : Int) * 1099511627776 = (316977221949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P08LogY * q11EdgeS002G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P08LogY) * q11EdgeS002G009082P08LogP6) / ((1 : Rat) - (q11EdgeS002G009082P08LogY ^ 2))))) + ((q11EdgeS002G009082P08LogUp - q11EdgeS002G009082P08LogDown) / q11EdgeS002G009082P08LogDown)) + ((q11EdgeS002G009082P08LogK : Rat) * L2.hi))) = q11EdgeS002G009082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P08LogValue : QI := ⟨((39622152283 : Rat) / 137438953472), ((316977221949 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P08LogValue_exact : logI q11EdgeS002G009082P08LogArgument = q11EdgeS002G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P08LogArgument q11EdgeS002G009082P08LogK q11EdgeS002G009082P08LogPositive q11EdgeS002G009082P08LogValue q11EdgeS002G009082P08LogK_exact q11EdgeS002G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08LogArgument = N3.frac (131522063425593569050139591141189999054321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (131522063425593569050139591141189999054321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131522063425593569050139591141189999054320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P08LogPositive.lo = N3.frac (39622152283) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G009082P08LogPositive.hi = N3.frac (316977221949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082P08LogValue.lo = N3.frac (39622152283) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G009082P08LogValue.hi = N3.frac (316977221949) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39622152283 : Int) * 137438953472 = (39622152283 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G009082P08LogPositive.lo = q11EdgeS002G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316977221949 : Int) * 1099511627776 = (316977221949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082P08LogPositive.hi = q11EdgeS002G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P08AtanMagnitude : Rat := ((359306612805559811111 : Rat) / 49201843662500000000)
def q11EdgeS002G009082P08AtanReduced : Rat := ((49201843662500000000 : Rat) / 359306612805559811111)
def q11EdgeS002G009082P08AtanRatio : Rat := ((-162499238155559811111 : Rat) / 1486428294884739244444)
def q11EdgeS002G009082P08AtanDown : Rat := ((-120200754031 : Rat) / 1099511627776)
def q11EdgeS002G009082P08AtanUp : Rat := ((-60100377015 : Rat) / 549755813888)
def q11EdgeS002G009082P08AtanIndex : Nat := 1
theorem q11EdgeS002G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P08AtanArgument = q11EdgeS002G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P08AtanArgument = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (359306612805559811111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359306612805559811111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P08AtanMagnitude = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (359306612805559811111 : Int) * 49201843662500000000 = (359306612805559811111 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082P08AtanArgument = q11EdgeS002G009082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P08AtanMagnitude = q11EdgeS002G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P08AtanMagnitude = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (359306612805559811111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310104769143059811110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (359306612805559811111 : Int) = (49201843662500000000 : Int) * 1 * (359306612805559811111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P08AtanMagnitude) = N3.frac (49201843662500000000) (359306612805559811111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P08AtanReduced = N3.frac (49201843662500000000) (359306612805559811111) := rfl
  have hInt14 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 359306612805559811111 = (49201843662500000000 : Int) * 359306612805559811111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P08AtanMagnitude) = q11EdgeS002G009082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P08AtanIndex_exact : atIdx q11EdgeS002G009082P08AtanReduced = q11EdgeS002G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P08AtanReduced = N3.frac (49201843662500000000) (359306612805559811111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (359306612805559811111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359306612805559811110 rfl
  have hInt12 : (1 : Int) * 359306612805559811111 ≤ (49201843662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34308136494440188889 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G009082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (359306612805559811111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359306612805559811110 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (49201843662500000000 : Int) * 8 < (3 : Int) * 359306612805559811111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684305089116679433332 rfl
  have hBridge25 : q11EdgeS002G009082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G009082P08AtanIndex]
theorem q11EdgeS002G009082P08AtanRatio_exact : (q11EdgeS002G009082P08AtanReduced - (q11EdgeS002G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P08AtanReduced * ((q11EdgeS002G009082P08AtanIndex : Rat) / 4)) = q11EdgeS002G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P08AtanReduced = N3.frac (49201843662500000000) (359306612805559811111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G009082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G009082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G009082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1437226451222239244444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 4 - (1 : Int) * 359306612805559811111) * (1437226451222239244444 : Int) = (-162499238155559811111 : Int) * 359306612805559811111 * 4 := rfl
  have hBridge16 : (q11EdgeS002G009082P08AtanReduced - ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-162499238155559811111) (1437226451222239244444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (1 : Int) * (359306612805559811111 : Int) = (12300460915625000000 : Int) * 359306612805559811111 * 4 := rfl
  have hBridge22 : (q11EdgeS002G009082P08AtanReduced * ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12300460915625000000) (359306612805559811111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 359306612805559811111 + (12300460915625000000 : Int) * 1) * (359306612805559811111 : Int) = (371607073721184811111 : Int) * 1 * 359306612805559811111 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P08AtanReduced * ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (371607073721184811111) (359306612805559811111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1437226451222239244444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (359306612805559811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1486428294884739244444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371607073721184811111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-162499238155559811111 : Int) * 359306612805559811111 * (1486428294884739244444 : Int) = (-162499238155559811111 : Int) * 1437226451222239244444 * (371607073721184811111 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P08AtanReduced - ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P08AtanReduced * ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-162499238155559811111) (1486428294884739244444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P08AtanRatio = N3.frac (-162499238155559811111) (1486428294884739244444) := rfl
  have hInt35 : (1486428294884739244444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1486428294884739244444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-162499238155559811111 : Int) * 1486428294884739244444 = (-162499238155559811111 : Int) * 1486428294884739244444 := rfl
  have hBridge38 : ((q11EdgeS002G009082P08AtanReduced - ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P08AtanReduced * ((q11EdgeS002G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P08AtanDown_exact : rdn q11EdgeS002G009082P08AtanRatio = q11EdgeS002G009082P08AtanDown := by
  have hBridge1 : q11EdgeS002G009082P08AtanRatio = N3.frac (-162499238155559811111) (1486428294884739244444) := rfl
  have hInt2 : 0 < (1486428294884739244444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120200754031 : Int) * 1486428294884739244444 ≤ (-162499238155559811111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1379821597803326334628 rfl
  have hInt4 : (-162499238155559811111 : Int) * 1099511627776 < ((-120200754031 : Int)+1) * 1486428294884739244444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106606697081412909815 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P08AtanRatio) = N3.frac (-120200754031) 1099511627776 := root129_rdn_cert (-120200754031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120200754031 : Int) * 1099511627776 = (-120200754031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P08AtanRatio) = q11EdgeS002G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P08AtanUp_exact : rup q11EdgeS002G009082P08AtanRatio = q11EdgeS002G009082P08AtanUp := by
  have hBridge1 : q11EdgeS002G009082P08AtanRatio = N3.frac (-162499238155559811111) (1486428294884739244444) := rfl
  have hInt2 : 0 < (1486428294884739244444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120200754030 : Int)-1) * 1486428294884739244444 < (-162499238155559811111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379821597803326334627 rfl
  have hInt4 : (-162499238155559811111 : Int) * 1099511627776 ≤ (-120200754030 : Int) * 1486428294884739244444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106606697081412909816 rfl
  have hBridge5 : (rup q11EdgeS002G009082P08AtanRatio) = N3.frac (-120200754030) 1099511627776 := root129_rup_cert (-120200754030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P08AtanUp = N3.frac (-60100377015) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120200754030 : Int) * 549755813888 = (-60100377015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P08AtanRatio) = q11EdgeS002G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P08AtanH0 : Rat := ((8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G009082P08AtanH1 : Rat := ((2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G009082P08AtanH2 : Rat := ((1214068757167696481766199588726175163956816686173267047839085742841654409893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G009082P08AtanH3 : Rat := ((143356867678917359219519646937667470526718766462975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G009082P08AtanH4 : Rat := ((13168150024334332257027287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P08AtanP1 : Rat := ((14448221269620962748961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082P08AtanP2 : Rat := ((208751097855927584754975650438615201906579521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082P08AtanP3 : Rat := ((3016082052098739883353882852402308334612353087514025816672906627681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082P08AtanP4 : Rat := ((43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082P08AtanP5 : Rat := ((629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082P08AtanP6 : Rat := ((9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082P08AtanH6_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 6 0 = q11EdgeS002G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P08AtanH5_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 5 1 = q11EdgeS002G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14448221269620962748961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH6)) = q11EdgeS002G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 5 0 q11EdgeS002G009082P08AtanH6 q11EdgeS002G009082P08AtanH5 q11EdgeS002G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89005232e5dd3ad3 : q11EdgeS002G009082P08AtanH4 = N3.frac (13168150024334332257027287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanH4_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 4 2 = q11EdgeS002G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH4 = N3.frac (13168150024334332257027287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89005232e5dd3ad3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14448221269620962748961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14448221269620962748961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH5) = N3.frac (-14448221269620962748961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14448221269620962748961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168150024334332257027287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH5)) = N3.frac (13168150024334332257027287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168150024334332257027287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168150024334332257027287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH5)) = q11EdgeS002G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 4 1 q11EdgeS002G009082P08AtanH5 q11EdgeS002G009082P08AtanH4 q11EdgeS002G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0fbc07067ab72488 : q11EdgeS002G009082P08AtanH3 = N3.frac (143356867678917359219519646937667470526718766462975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanH3_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 3 3 = q11EdgeS002G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH3 = N3.frac (143356867678917359219519646937667470526718766462975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fbc07067ab72488
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH4 = N3.frac (13168150024334332257027287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89005232e5dd3ad3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14448221269620962748961 : Int) * (13168150024334332257027287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-190256345263147097520735928749221202745507898807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH4) = N3.frac (-190256345263147097520735928749221202745507898807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-190256345263147097520735928749221202745507898807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143356867678917359219519646937667470526718766462975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH4)) = N3.frac (143356867678917359219519646937667470526718766462975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143356867678917359219519646937667470526718766462975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143356867678917359219519646937667470526718766462975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH4)) = q11EdgeS002G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 3 2 q11EdgeS002G009082P08AtanH4 q11EdgeS002G009082P08AtanH3 q11EdgeS002G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37a2469cde79c5ac : q11EdgeS002G009082P08AtanH2 = N3.frac (1214068757167696481766199588726175163956816686173267047839085742841654409893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanH2_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 2 4 = q11EdgeS002G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH2 = N3.frac (1214068757167696481766199588726175163956816686173267047839085742841654409893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37a2469cde79c5ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH3 = N3.frac (143356867678917359219519646937667470526718766462975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fbc07067ab72488
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14448221269620962748961 : Int) * (143356867678917359219519646937667470526718766462975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2071251744744771727005115857733473502325930872307378027837470930826218975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH3) = N3.frac (-2071251744744771727005115857733473502325930872307378027837470930826218975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2071251744744771727005115857733473502325930872307378027837470930826218975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214068757167696481766199588726175163956816686173267047839085742841654409893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH3)) = N3.frac (1214068757167696481766199588726175163956816686173267047839085742841654409893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214068757167696481766199588726175163956816686173267047839085742841654409893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214068757167696481766199588726175163956816686173267047839085742841654409893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH3)) = q11EdgeS002G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 2 3 q11EdgeS002G009082P08AtanH3 q11EdgeS002G009082P08AtanH2 q11EdgeS002G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57735b800f585bec : q11EdgeS002G009082P08AtanH1 = N3.frac (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanH1_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 1 5 = q11EdgeS002G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH1 = N3.frac (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57735b800f585bec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH2 = N3.frac (1214068757167696481766199588726175163956816686173267047839085742841654409893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37a2469cde79c5ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14448221269620962748961 : Int) * (1214068757167696481766199588726175163956816686173267047839085742841654409893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17541134040092599980469393162918204130009634396808524955146425464815971521819623064321305553871173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH2) = N3.frac (-17541134040092599980469393162918204130009634396808524955146425464815971521819623064321305553871173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17541134040092599980469393162918204130009634396808524955146425464815971521819623064321305553871173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH2)) = N3.frac (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH2)) = q11EdgeS002G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 1 4 q11EdgeS002G009082P08AtanH2 q11EdgeS002G009082P08AtanH1 q11EdgeS002G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28ccd049e0cb07e9 : q11EdgeS002G009082P08AtanH0 = N3.frac (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanH0_exact : hsum (-q11EdgeS002G009082P08AtanDown ^ 2) 0 6 = q11EdgeS002G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge8 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (-14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P08AtanH0 = N3.frac (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28ccd049e0cb07e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P08AtanH1 = N3.frac (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57735b800f585bec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14448221269620962748961 : Int) * (2449523892448558545185780677462914488236114088925125424333686631569847811754820212212199904857874107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35391263203319995150845399763989419369587482153264526405045989232624399665384250707423083814964926130863589946489183052827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH1) = N3.frac (-35391263203319995150845399763989419369587482153264526405045989232624399665384250707423083814964926130863589946489183052827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35391263203319995150845399763989419369587482153264526405045989232624399665384250707423083814964926130863589946489183052827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH1)) = N3.frac (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P08AtanDown ^ 2)) * q11EdgeS002G009082P08AtanH1)) = q11EdgeS002G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P08AtanDown ^ 2) 0 5 q11EdgeS002G009082P08AtanH1 q11EdgeS002G009082P08AtanH0 q11EdgeS002G009082P08AtanH1_exact hBridge33
theorem q11EdgeS002G009082P08AtanP0_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98273814830f4323 : q11EdgeS002G009082P08AtanP1 = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP1_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP1 = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98273814830f4323
  have hBridge2 : q11EdgeS002G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP0 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14448221269620962748961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14448221269620962748961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP0 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 0 q11EdgeS002G009082P08AtanP0 q11EdgeS002G009082P08AtanP1 q11EdgeS002G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9eab367c6eaa204 : q11EdgeS002G009082P08AtanP2 = N3.frac (208751097855927584754975650438615201906579521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP2_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP2 = N3.frac (208751097855927584754975650438615201906579521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9eab367c6eaa204
  have hBridge2 : q11EdgeS002G009082P08AtanP1 = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98273814830f4323
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14448221269620962748961 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (208751097855927584754975650438615201906579521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP1 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (208751097855927584754975650438615201906579521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208751097855927584754975650438615201906579521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (208751097855927584754975650438615201906579521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP1 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 1 q11EdgeS002G009082P08AtanP1 q11EdgeS002G009082P08AtanP2 q11EdgeS002G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16389785c70dcfc2 : q11EdgeS002G009082P08AtanP3 = N3.frac (3016082052098739883353882852402308334612353087514025816672906627681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP3_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP3 = N3.frac (3016082052098739883353882852402308334612353087514025816672906627681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16389785c70dcfc2
  have hBridge2 : q11EdgeS002G009082P08AtanP2 = N3.frac (208751097855927584754975650438615201906579521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9eab367c6eaa204
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208751097855927584754975650438615201906579521 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3016082052098739883353882852402308334612353087514025816672906627681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP2 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (3016082052098739883353882852402308334612353087514025816672906627681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3016082052098739883353882852402308334612353087514025816672906627681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3016082052098739883353882852402308334612353087514025816672906627681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP2 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 2 q11EdgeS002G009082P08AtanP2 q11EdgeS002G009082P08AtanP3 q11EdgeS002G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_006b480f641dd424 : q11EdgeS002G009082P08AtanP4 = N3.frac (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP4_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP4 = N3.frac (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006b480f641dd424
  have hBridge2 : q11EdgeS002G009082P08AtanP3 = N3.frac (3016082052098739883353882852402308334612353087514025816672906627681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16389785c70dcfc2
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3016082052098739883353882852402308334612353087514025816672906627681 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP3 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP3 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 3 q11EdgeS002G009082P08AtanP3 q11EdgeS002G009082P08AtanP4 q11EdgeS002G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4379f4be19d74b63 : q11EdgeS002G009082P08AtanP5 = N3.frac (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP5_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP5 = N3.frac (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4379f4be19d74b63
  have hBridge2 : q11EdgeS002G009082P08AtanP4 = N3.frac (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006b480f641dd424
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43577020856055054272935316819184934605243065955320774737800049630876819473683869896589441 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP4 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP4 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 4 q11EdgeS002G009082P08AtanP4 q11EdgeS002G009082P08AtanP5 q11EdgeS002G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c34823ad169d764f : q11EdgeS002G009082P08AtanP6 = N3.frac (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanP6_exact : (q11EdgeS002G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P08AtanP6 = N3.frac (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c34823ad169d764f
  have hBridge2 : q11EdgeS002G009082P08AtanP5 = N3.frac (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4379f4be19d74b63
  have hBridge3 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120200754031 : Int) * (-120200754031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448221269620962748961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P08AtanDown ^ 2) = (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanDown) := pow_two q11EdgeS002G009082P08AtanDown
  have hBridge10 : (q11EdgeS002G009082P08AtanDown ^ 2) = N3.frac (14448221269620962748961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629610439599170929243480151511481162922429520026344172883440395231826625055104177987283665065491483081766320801 : Int) * (14448221269620962748961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P08AtanP5 * (q11EdgeS002G009082P08AtanDown ^ 2)) = N3.frac (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P08AtanP5 * (q11EdgeS002G009082P08AtanDown ^ 2)) = q11EdgeS002G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P08AtanDown ^ 2) 5 q11EdgeS002G009082P08AtanP5 q11EdgeS002G009082P08AtanP6 q11EdgeS002G009082P08AtanP5_exact hBridge19
def q11EdgeS002G009082P08AtanSeries : QI := ⟨((-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879 : Rat) / (45045 * 2 ^ 520)), ((-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G009082P08AtanShifted : QI := ⟨((2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G009082P08AtanPositive : QI := ⟨((21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G009082P08AtanValue : QI := ⟨((1577477244937 : Rat) / 1099511627776), ((1577477244939 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ab62da009e28f8de : q11EdgeS002G009082P08AtanSeries.lo = N3.frac (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5202f08ecd6b0a92 : q11EdgeS002G009082P08AtanSeries.hi = N3.frac (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanSeries_exact : atser q11EdgeS002G009082P08AtanRatio = q11EdgeS002G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P08AtanRatio q11EdgeS002G009082P08AtanDown q11EdgeS002G009082P08AtanUp q11EdgeS002G009082P08AtanH0 q11EdgeS002G009082P08AtanP6 q11EdgeS002G009082P08AtanSeries
    q11EdgeS002G009082P08AtanDown_exact q11EdgeS002G009082P08AtanUp_exact q11EdgeS002G009082P08AtanH0_exact q11EdgeS002G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08AtanDown = N3.frac (-120200754031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P08AtanUp = N3.frac (-60100377015) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082P08AtanH0 = N3.frac (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28ccd049e0cb07e9
  have hBridge7 : q11EdgeS002G009082P08AtanP6 = N3.frac (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c34823ad169d764f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120200754031 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120200754030 rfl
  have hBridge11 : q11EdgeS002G009082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-120200754031 : Int) * (8912104564367818268006914531226446725182843089999994945553188681180719610622970488684298065300712659794540900939080881495013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1071241688640128530644807570175189791575828375762357388241682069894336956576069770388913180559100138468971393830347597951796717166147403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) = N3.frac (-1071241688640128530644807570175189791575828375762357388241682069894336956576069770388913180559100138468971393830347597951796717166147403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G009082P08AtanDown) = N3.frac (120200754031) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120200754031) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120200754031 : Int) * (9096750944992145884010188835847072894797710510479168262129071055015048611499991859378201989602726212560688615717871754969015955437761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) = N3.frac (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat)) = N3.frac (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1071241688640128530644807570175189791575828375762357388241682069894336956576069770388913180559100138468971393830347597951796717166147403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) - (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat))) = N3.frac (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1071241688640128530644807570175189791575828375762357388241682069894336956576069770388913180559100138468971393830347597951796717166147403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1093436322820267738630777764155516244558906740572049952225638202258385527154418599447621597955272112883043554957885783309832988885688766890364591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16835672573776359320413478626509762357973990571599661832317621680447514398461598960480124574046289327869953907294522927332846902971554730344320198348258482684249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) + (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat))) = N3.frac (-16835672573776359320413478626509762357973990571599661832317621680447514398461598960480124574046289327869953907294522927332846902971554730344320198348258482684249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60100377015 : Int) * 1099511627776 - (-120200754031 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G009082P08AtanUp - q11EdgeS002G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16835672573776359320413478626509762357973990571599661832317621680447514398461598960480124574046289327869953907294522927332846902971554730344320198348258482684249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) + (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P08AtanUp - q11EdgeS002G009082P08AtanDown)) = N3.frac (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G009082P08AtanSeries.lo = N3.frac (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab62da009e28f8de
  have hBridge53 : q11EdgeS002G009082P08AtanSeries.hi = N3.frac (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5202f08ecd6b0a92
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) - (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat))) = q11EdgeS002G009082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G009082P08AtanDown * q11EdgeS002G009082P08AtanH0) + (((-q11EdgeS002G009082P08AtanDown) * q11EdgeS002G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P08AtanUp - q11EdgeS002G009082P08AtanDown)) = q11EdgeS002G009082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c368c320bf443249 : q11EdgeS002G009082P08AtanShifted.lo = N3.frac (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2ebb723a3c312fd : q11EdgeS002G009082P08AtanShifted.hi = N3.frac (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanShifted_exact : atanS q11EdgeS002G009082P08AtanReduced = q11EdgeS002G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P08AtanReduced q11EdgeS002G009082P08AtanRatio q11EdgeS002G009082P08AtanIndex q11EdgeS002G009082P08AtanSeries q11EdgeS002G009082P08AtanShifted
    q11EdgeS002G009082P08AtanIndex_exact q11EdgeS002G009082P08AtanRatio_exact q11EdgeS002G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G009082P08AtanSeries.lo = N3.frac (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab62da009e28f8de
  have hBridge9 : q11EdgeS002G009082P08AtanSeries.hi = N3.frac (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5202f08ecd6b0a92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16835672573783936834130623081938473647879588299174455056029785986616438071203249572183304694940461345543783943036802419168705051449891872957298021502808709299879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G009082P08AtanSeries.lo) = N3.frac (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16835672573635740156964494756447178310757957395357216228981278054957063673215274090504988231687970139457458911453628523220483141643229276279846657536636641706329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G009082P08AtanSeries.hi) = N3.frac (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G009082P08AtanShifted.lo = N3.frac (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c368c320bf443249
  have hBridge21 : q11EdgeS002G009082P08AtanShifted.hi = N3.frac (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ebb723a3c312fd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G009082P08AtanSeries.lo) = q11EdgeS002G009082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G009082P08AtanSeries.hi) = q11EdgeS002G009082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G009082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_928db34637dd77e3 : q11EdgeS002G009082P08AtanPositive.lo = N3.frac (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3c7a5600b558560 : q11EdgeS002G009082P08AtanPositive.hi = N3.frac (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P08AtanPositive_exact : atanP q11EdgeS002G009082P08AtanMagnitude = q11EdgeS002G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P08AtanMagnitude q11EdgeS002G009082P08AtanReduced q11EdgeS002G009082P08AtanShifted q11EdgeS002G009082P08AtanPositive
    q11EdgeS002G009082P08AtanReduced_exact q11EdgeS002G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08AtanMagnitude = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (359306612805559811111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310104769143059811110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P08AtanShifted.lo = N3.frac (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c368c320bf443249
  have hBridge24 : q11EdgeS002G009082P08AtanShifted.hi = N3.frac (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2ebb723a3c312fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2006632593122348364168578664307490912564419391477860849707977201537750059759400446370340932873542954930127139714073707022450695093720811015183143187361581990612806206561441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P08AtanShifted.hi) = N3.frac (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2006632593108215227660080173392966962776040616328338050738669335941519591948373960145467461046165766919512198060176505829864347308410842836650206717747619453411173029340784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P08AtanShifted.lo) = N3.frac (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P08AtanPositive.lo = N3.frac (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_928db34637dd77e3
  have hBridge46 : q11EdgeS002G009082P08AtanPositive.hi = N3.frac (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3c7a5600b558560
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P08AtanShifted.hi) = q11EdgeS002G009082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P08AtanShifted.lo) = q11EdgeS002G009082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P08AtanValue_exact : atanI q11EdgeS002G009082P08AtanArgument = q11EdgeS002G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P08AtanArgument q11EdgeS002G009082P08AtanMagnitude q11EdgeS002G009082P08AtanPositive q11EdgeS002G009082P08AtanValue
    q11EdgeS002G009082P08AtanMagnitude_exact q11EdgeS002G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08AtanArgument = N3.frac (359306612805559811111) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (359306612805559811111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359306612805559811111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P08AtanPositive.lo = N3.frac (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_928db34637dd77e3
  have hBridge10 : q11EdgeS002G009082P08AtanPositive.hi = N3.frac (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3c7a5600b558560
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1577477244937 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12014437730034755559418746579549509074589197365950590485326977952458194758442225538020752673307701158618684470571745452788186514715892620617465823185893392072957197164899991552 rfl
  have hInt13 : (21154740385338148565804389963557907544365013422454065708179805125134867094425301206238265014826344396556549686283779387387778520366011284391920628791253362152872113525584570377 : Int) * 1099511627776 < ((1577477244937 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2730550263233415494055666409810411306570666730450394858900508015130839927462630994450937457574334117267484598080848887072832617395048132391252529340450799927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P08AtanPositive.lo) = N3.frac (1577477244937) 1099511627776 := root129_rdn_cert (1577477244937 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1577477244939 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12808997745867602259091420927627109317616264887031114184455016312626277410417730722647900260114966629576198163477609797582962563632429162731086474072155277213317128443444330495 rfl
  have hInt17 : (21154740385352281702386613394438772349420764262550388109054912311213102488957465122301083660083245867229523078592086764959795713494584224269758660921422028455117338465436948471 : Int) * 1099511627776 ≤ (1577477244939 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1935990247400568794382992061732811063543599209369871159772469654962757275487125809823789870767068646309970905174984542278056568478511590277631878454188914786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G009082P08AtanPositive.hi) = N3.frac (1577477244939) 1099511627776 := root129_rup_cert (1577477244939 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P08AtanValue.lo = N3.frac (1577477244937) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082P08AtanValue.hi = N3.frac (1577477244939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577477244937 : Int) * 1099511627776 = (1577477244937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P08AtanPositive.lo) = q11EdgeS002G009082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577477244939 : Int) * 1099511627776 = (1577477244939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P08AtanPositive.hi) = q11EdgeS002G009082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P08 : EV := ⟨⟨((-414840627997 : Rat) / 549755813888), ((-829681253885 : Rat) / 1099511627776)⟩, ⟨((39622152283 : Rat) / 274877906944), ((316977221949 : Rat) / 2199023255552)⟩, ⟨((1577477244937 : Rat) / 1099511627776), ((1577477244939 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082P08AtU_exact : edge q11EdgeS002G009082P08U q11EdgeS002G009082Y = q11EdgeS002G009082P08 := by
  refine q11Edge082_exact q11EdgeS002G009082P08U q11EdgeS002G009082Y q11EdgeS002G009082P08LogArgument q11EdgeS002G009082P08AtanArgument q11EdgeS002G009082P08LogValue q11EdgeS002G009082P08AtanValue q11EdgeS002G009082P08
    q11EdgeS002G009082P08LogArgument_exact q11EdgeS002G009082P08AtanArgument_exact q11EdgeS002G009082P08LogValue_exact q11EdgeS002G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P08U = N3.frac (359306612805559811111) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (359306612805559811111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359306612805559811111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P08LogValue.lo = N3.frac (39622152283) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G009082P08LogValue.hi = N3.frac (316977221949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39622152283 : Int) * (274877906944 : Int) = (39622152283 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) = N3.frac (39622152283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316977221949 : Int) * (2199023255552 : Int) = (316977221949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) = N3.frac (316977221949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P08AtanValue.lo = N3.frac (1577477244937) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082P08AtanValue.hi = N3.frac (1577477244939) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39622152283 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235255754661 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235255754661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (359306612805559811111 : Int) * (-235255754661 : Int) * (86305397871690823793461166080000 : Int) = (-84528948350259699819490917838371 : Int) * 313977208394829445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (-84528948350259699819490917838371) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1577477244937 : Int) * (2157634946792270594836529152 : Int) = (485092429915884335386015625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.lo) = N3.frac (485092429915884335386015625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-84528948350259699819490917838371 : Int) * 2157634946792270594836529152 + (485092429915884335386015625 : Int) * 86305397871690823793461166080000) * (86305397871690823793461166080000 : Int) = (-65125251153624326404050292838371 : Int) * 86305397871690823793461166080000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.lo)) = N3.frac (-65125251153624326404050292838371) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316977221949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882046033603 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882046033603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (359306612805559811111 : Int) * (-1882046033603 : Int) * (690443182973526590347689328640000 : Int) = (-676231585478032730367439438762933 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (-676231585478032730367439438762933) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1577477244939 : Int) * (2157634946792270594836529152 : Int) = (485092429916499358431796875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.hi) = N3.frac (485092429916499358431796875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-676231585478032730367439438762933 : Int) * 2157634946792270594836529152 + (485092429916499358431796875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-521002007904752935669264438762933 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.hi)) = N3.frac (-521002007904752935669264438762933) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86305397871690823793461166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-829681255994 : Int) * 86305397871690823793461166080000 ≤ (-65125251153624326404050292838371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4032174894525759631456001327104 rfl
  have hInt80 : (-65125251153624326404050292838371 : Int) * 1099511627776 < ((-829681255994 : Int)+1) * 86305397871690823793461166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82273222977165064162005164752895 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.lo))) = N3.frac (-829681255994) 1099511627776 := root129_rdn_cert (-829681255994 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-829681253885 : Int)-1) * 690443182973526590347689328640000 < (-521002007904752935669264438762933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597147958205591851993196493012991 rfl
  have hInt84 : (-521002007904752935669264438762933 : Int) * 1099511627776 ≤ (-829681253885 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93295224767934738354492835627008 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.hi))) = N3.frac (-829681253885) 1099511627776 := root129_rup_cert (-829681253885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P08.g.lo = N3.frac (-414840627997) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-829681255994 : Int) * 549755813888 = (-414840627997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.lo))) = q11EdgeS002G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P08.g.hi = N3.frac (-829681253885) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-829681253885 : Int) * 1099511627776 = (-829681253885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P08AtanValue.hi))) = q11EdgeS002G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P08.l.lo = N3.frac (39622152283) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39622152283 : Int) * 274877906944 = (39622152283 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.lo) = q11EdgeS002G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P08.l.hi = N3.frac (316977221949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316977221949 : Int) * 2199023255552 = (316977221949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P08LogValue.hi) = q11EdgeS002G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P08.a.lo = N3.frac (1577477244937) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577477244937 : Int) * 1099511627776 = (1577477244937 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082P08AtanValue.lo = q11EdgeS002G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P08.a.hi = N3.frac (1577477244939) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577477244939 : Int) * 1099511627776 = (1577477244939 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082P08AtanValue.hi = q11EdgeS002G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P08_exact : edge (q11EdgeS002G009082X - pinnedEdge 8) q11EdgeS002G009082Y = q11EdgeS002G009082P08 := by
  rw [q11EdgeS002G009082P08U_exact]
  exact q11EdgeS002G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
