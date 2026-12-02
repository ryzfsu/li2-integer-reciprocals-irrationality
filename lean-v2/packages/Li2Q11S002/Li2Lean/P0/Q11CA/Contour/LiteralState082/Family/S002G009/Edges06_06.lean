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
def q11EdgeS002G009082P06U : Rat := ((437800914904267172361 : Rat) / 313977208394829445000)
def q11EdgeS002G009082P06LogArgument : Rat := ((194090462510802477351288044917758482314321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082P06AtanArgument : Rat := ((437800914904267172361 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082P06U_exact : q11EdgeS002G009082X - pinnedEdge 6 = q11EdgeS002G009082P06U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (32 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (437800914904267172361 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 6) = N3.frac (437800914904267172361) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P06U = N3.frac (437800914904267172361) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (437800914904267172361 : Int) * 313977208394829445000 = (437800914904267172361 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 6) = q11EdgeS002G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P06LogArgument_exact : q11EdgeS002G009082P06U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P06LogArgument := by
  have hBridge1 : q11EdgeS002G009082P06U = N3.frac (437800914904267172361) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (437800914904267172361 : Int) * (437800914904267172361 : Int) * (98581687391410157710469410639008025000000 : Int) = (191669641091013385937381794917758482314321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082P06U * q11EdgeS002G009082P06U) = N3.frac (191669641091013385937381794917758482314321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06U ^ 2) = (q11EdgeS002G009082P06U * q11EdgeS002G009082P06U) := pow_two q11EdgeS002G009082P06U
  have hBridge8 : (q11EdgeS002G009082P06U ^ 2) = N3.frac (191669641091013385937381794917758482314321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((191669641091013385937381794917758482314321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P06U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P06LogArgument = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 = (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P06U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P06AtanArgument_exact : q11EdgeS002G009082P06U / q11EdgeS002G009082Y = q11EdgeS002G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P06U = N3.frac (437800914904267172361) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (437800914904267172361 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (437800914904267172361 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P06U / q11EdgeS002G009082Y) = N3.frac (437800914904267172361) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P06AtanArgument = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (437800914904267172361 : Int) * 49201843662500000000 = (437800914904267172361 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P06U / q11EdgeS002G009082Y) = q11EdgeS002G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P06LogK : Int := 1
def q11EdgeS002G009082P06LogDown : Rat := ((541187531929 : Rat) / 549755813888)
def q11EdgeS002G009082P06LogUp : Rat := ((1082375063859 : Rat) / 1099511627776)
def q11EdgeS002G009082P06LogY : Rat := ((-8568281959 : Rat) / 1090943345817)
theorem q11EdgeS002G009082P06LogK_exact : logRed q11EdgeS002G009082P06LogArgument = q11EdgeS002G009082P06LogK := by
  have hBridge1 : q11EdgeS002G009082P06LogArgument = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-43350643992601018708158122733902189259919 : Int) * 194090462510802477351288044917758482314321 + (85349995169571581576013921123496822341173 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P06LogArgument.num = (194090462510802477351288044917758482314321 : Int) ∧ q11EdgeS002G009082P06LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (-43350643992601018708158122733902189259919) (85349995169571581576013921123496822341173) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 194090462510802477351288044917758482314321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194090462510802477351288044917758482314321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194090462510802477351288044917758482314321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194090462510802477351288044917758482314321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P06LogArgument / pow2z (1 : Int)) = N3.frac (194090462510802477351288044917758482314321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197163374782820315420938821278016050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197163374782820315420938821278016049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194090462510802477351288044917758482314321 : Int) * 3 ≤ (4 : Int) * 197163374782820315420938821278016050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206382111598873829629891150358788753057037 rfl
  have hBridge42 : (q11EdgeS002G009082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197163374782820315420938821278016050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197163374782820315420938821278016049999999 rfl
  have hInt45 : (2 : Int) * 197163374782820315420938821278016050000000 ≤ (194090462510802477351288044917758482314321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187944637966766801211986492197243346942963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194090462510802477351288044917758482314321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G009082P06LogDown_exact : rdn (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK) = q11EdgeS002G009082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogArgument = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194090462510802477351288044917758482314321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK) = N3.frac (194090462510802477351288044917758482314321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197163374782820315420938821278016050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082375063858 : Int) * 197163374782820315420938821278016050000000 ≤ (194090462510802477351288044917758482314321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35210071449732406669361648351469486180096 rfl
  have hInt18 : (194090462510802477351288044917758482314321 : Int) * 1099511627776 < ((1082375063858 : Int)+1) * 197163374782820315420938821278016050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161953303333087908751577172926546563819903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK)) = N3.frac (1082375063858) 1099511627776 := root129_rdn_cert (1082375063858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P06LogDown = N3.frac (541187531929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082375063858 : Int) * 549755813888 = (541187531929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK)) = q11EdgeS002G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P06LogUp_exact : rup (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK) = q11EdgeS002G009082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogArgument = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194090462510802477351288044917758482314321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (194090462510802477351288044917758482314321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK) = N3.frac (194090462510802477351288044917758482314321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197163374782820315420938821278016050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082375063859 : Int)-1) * 197163374782820315420938821278016050000000 < (194090462510802477351288044917758482314321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35210071449732406669361648351469486180095 rfl
  have hInt18 : (194090462510802477351288044917758482314321 : Int) * 1099511627776 ≤ (1082375063859 : Int) * 197163374782820315420938821278016050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161953303333087908751577172926546563819904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK)) = N3.frac (1082375063859) 1099511627776 := root129_rup_cert (1082375063859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P06LogUp = N3.frac (1082375063859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082375063859 : Int) * 1099511627776 = (1082375063859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P06LogArgument / pow2z q11EdgeS002G009082P06LogK)) = q11EdgeS002G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P06LogY_exact : logCoordinate q11EdgeS002G009082P06LogDown = q11EdgeS002G009082P06LogY := by
  have hBridge1 : q11EdgeS002G009082P06LogDown = N3.frac (541187531929) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((541187531929 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-8568281959 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P06LogDown - (1 : Rat)) = N3.frac (-8568281959) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((541187531929 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1090943345817 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P06LogDown + (1 : Rat)) = N3.frac (1090943345817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8568281959 : Int) * 549755813888 * (1090943345817 : Int) = (-8568281959 : Int) * 549755813888 * (1090943345817 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P06LogDown - (1 : Rat)) / (q11EdgeS002G009082P06LogDown + (1 : Rat))) = N3.frac (-8568281959) (1090943345817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P06LogDown = ((q11EdgeS002G009082P06LogDown - (1 : Rat)) / (q11EdgeS002G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P06LogDown = N3.frac (-8568281959) (1090943345817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt23 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8568281959 : Int) * 1090943345817 = (-8568281959 : Int) * 1090943345817 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P06LogDown = q11EdgeS002G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P06LogH0 : Rat := ((919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628 : Rat) / 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865)
def q11EdgeS002G009082P06LogH1 : Rat := ((257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123 : Rat) / 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785)
def q11EdgeS002G009082P06LogH2 : Rat := ((129814452836951595085640068387660966160882088197170757558449976352717742688 : Rat) / 649043665252403922332406197612311523833979867925389878046057238575025850065)
def q11EdgeS002G009082P06LogH3 : Rat := ((15581968167384368745325985084940707630453107099735 : Rat) / 109068544059224306006525707975461625977706813894317)
def q11EdgeS002G009082P06LogH4 : Rat := ((1454710217856428365474612 : Rat) / 13091731221606294965372379)
def q11EdgeS002G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P06LogP1 : Rat := ((73415455728924877681 : Rat) / 1190157383782390451397489)
def q11EdgeS002G009082P06LogP2 : Rat := ((5389829139885728642871397012260811937761 : Rat) / 1416474598171744233850983220460540597113075505121)
def q11EdgeS002G009082P06LogP3 : Rat := ((395696762605749962835630307463359286855956695257181510012241 : Rat) / 1685827701954295902162094019772237724244103553052960722197551269026041169)
def q11EdgeS002G009082P06LogP4 : Rat := ((29050258157161333418974875721444535649271169803435947731709753607142647737693121 : Rat) / 2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641)
def q11EdgeS002G009082P06LogP5 : Rat := ((2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401 : Rat) / 2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449)
def q11EdgeS002G009082P06LogP6 : Rat := ((156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081 : Rat) / 2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561)
theorem q11EdgeS002G009082P06LogH6_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 6 0 = q11EdgeS002G009082P06LogH6 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P06LogH5_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 5 1 = q11EdgeS002G009082P06LogH5 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1190157383782390451397489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH6)) = q11EdgeS002G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 5 0 q11EdgeS002G009082P06LogH6 q11EdgeS002G009082P06LogH5 q11EdgeS002G009082P06LogH6_exact hBridge32
theorem q11EdgeS002G009082P06LogH4_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 4 2 = q11EdgeS002G009082P06LogH4 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH4 = N3.frac (1454710217856428365474612) (13091731221606294965372379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (1 : Int) * (13091731221606294965372379 : Int) = (73415455728924877681 : Int) * 1190157383782390451397489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH5) = N3.frac (73415455728924877681) (13091731221606294965372379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13091731221606294965372379 + (73415455728924877681 : Int) * 9) * (13091731221606294965372379 : Int) = (1454710217856428365474612 : Int) * 9 * 13091731221606294965372379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH5)) = N3.frac (1454710217856428365474612) (13091731221606294965372379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1454710217856428365474612 : Int) * 13091731221606294965372379 = (1454710217856428365474612 : Int) * 13091731221606294965372379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH5)) = q11EdgeS002G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 4 1 q11EdgeS002G009082P06LogH5 q11EdgeS002G009082P06LogH4 q11EdgeS002G009082P06LogH5_exact hBridge32
theorem q11EdgeS002G009082P06LogH3_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 3 3 = q11EdgeS002G009082P06LogH3 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH3 = N3.frac (15581968167384368745325985084940707630453107099735) (109068544059224306006525707975461625977706813894317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH4 = N3.frac (1454710217856428365474612) (13091731221606294965372379) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13091731221606294965372379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15581220579889186572360815425065946568243830556331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (1454710217856428365474612 : Int) * (15581220579889186572360815425065946568243830556331 : Int) = (106798213597453280738522839251580315610934772 : Int) * 1190157383782390451397489 * 13091731221606294965372379 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH4) = N3.frac (106798213597453280738522839251580315610934772) (15581220579889186572360815425065946568243830556331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15581220579889186572360815425065946568243830556331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109068544059224306006525707975461625977706813894317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15581220579889186572360815425065946568243830556331 + (106798213597453280738522839251580315610934772 : Int) * 7) * (109068544059224306006525707975461625977706813894317 : Int) = (15581968167384368745325985084940707630453107099735 : Int) * 7 * 15581220579889186572360815425065946568243830556331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH4)) = N3.frac (15581968167384368745325985084940707630453107099735) (109068544059224306006525707975461625977706813894317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109068544059224306006525707975461625977706813894317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109068544059224306006525707975461625977706813894317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15581968167384368745325985084940707630453107099735 : Int) * 109068544059224306006525707975461625977706813894317 = (15581968167384368745325985084940707630453107099735 : Int) * 109068544059224306006525707975461625977706813894317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH4)) = q11EdgeS002G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 3 2 q11EdgeS002G009082P06LogH4 q11EdgeS002G009082P06LogH3 q11EdgeS002G009082P06LogH4_exact hBridge32
theorem q11EdgeS002G009082P06LogH2_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 2 4 = q11EdgeS002G009082P06LogH2 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH2 = N3.frac (129814452836951595085640068387660966160882088197170757558449976352717742688) (649043665252403922332406197612311523833979867925389878046057238575025850065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH3 = N3.frac (15581968167384368745325985084940707630453107099735) (109068544059224306006525707975461625977706813894317) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109068544059224306006525707975461625977706813894317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129808733050480784466481239522462304766795973585077975609211447715005170013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (15581968167384368745325985084940707630453107099735 : Int) * (129808733050480784466481239522462304766795973585077975609211447715005170013 : Int) = (1143957294162123831765773039732278817222922418556389847705727542514535 : Int) * 1190157383782390451397489 * 109068544059224306006525707975461625977706813894317 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH3) = N3.frac (1143957294162123831765773039732278817222922418556389847705727542514535) (129808733050480784466481239522462304766795973585077975609211447715005170013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129808733050480784466481239522462304766795973585077975609211447715005170013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649043665252403922332406197612311523833979867925389878046057238575025850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129808733050480784466481239522462304766795973585077975609211447715005170013 + (1143957294162123831765773039732278817222922418556389847705727542514535 : Int) * 5) * (649043665252403922332406197612311523833979867925389878046057238575025850065 : Int) = (129814452836951595085640068387660966160882088197170757558449976352717742688 : Int) * 5 * 129808733050480784466481239522462304766795973585077975609211447715005170013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH3)) = N3.frac (129814452836951595085640068387660966160882088197170757558449976352717742688) (649043665252403922332406197612311523833979867925389878046057238575025850065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649043665252403922332406197612311523833979867925389878046057238575025850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649043665252403922332406197612311523833979867925389878046057238575025850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129814452836951595085640068387660966160882088197170757558449976352717742688 : Int) * 649043665252403922332406197612311523833979867925389878046057238575025850065 = (129814452836951595085640068387660966160882088197170757558449976352717742688 : Int) * 649043665252403922332406197612311523833979867925389878046057238575025850065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH3)) = q11EdgeS002G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 2 3 q11EdgeS002G009082P06LogH3 q11EdgeS002G009082P06LogH2 q11EdgeS002G009082P06LogH3_exact hBridge32
theorem q11EdgeS002G009082P06LogH1_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 1 5 = q11EdgeS002G009082P06LogH1 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH1 = N3.frac (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123) (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH2 = N3.frac (129814452836951595085640068387660966160882088197170757558449976352717742688) (649043665252403922332406197612311523833979867925389878046057238575025850065) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649043665252403922332406197612311523833979867925389878046057238575025850065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (129814452836951595085640068387660966160882088197170757558449976352717742688 : Int) * (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) = (9530387215225826321588914471629273785509006354864677185034842372237268786874566140768832146528 : Int) * 1190157383782390451397489 * 649043665252403922332406197612311523833979867925389878046057238575025850065 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH2) = N3.frac (9530387215225826321588914471629273785509006354864677185034842372237268786874566140768832146528) (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 + (9530387215225826321588914471629273785509006354864677185034842372237268786874566140768832146528 : Int) * 3) * (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) = (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123 : Int) * 3 * 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH2)) = N3.frac (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123) (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123 : Int) * 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 = (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123 : Int) * 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH2)) = q11EdgeS002G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 1 4 q11EdgeS002G009082P06LogH2 q11EdgeS002G009082P06LogH1 q11EdgeS002G009082P06LogH2_exact hBridge32
theorem q11EdgeS002G009082P06LogH0_exact : hsum (q11EdgeS002G009082P06LogY ^ 2) 0 6 = q11EdgeS002G009082P06LogH0 := by
  have hBridge1 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt2 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge6 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge8 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P06LogH0 = N3.frac (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628) (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P06LogH1 = N3.frac (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123) (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785) := rfl
  have hInt19 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73415455728924877681 : Int) * (257497567252993443458181878023999153052475158823839034609950261938287048524083240488794828642642123 : Int) * (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) = (18904301248967996476542513001736613818256547282472460492608162137459645816862446374443182402403480981654229768433156763 : Int) * 1190157383782390451397489 * 772464110597334652895580867328582571336068949452452509798295681287744433765889097767962179431486785 := rfl
  have hBridge23 : ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH1) = N3.frac (18904301248967996476542513001736613818256547282472460492608162137459645816862446374443182402403480981654229768433156763) (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 + (18904301248967996476542513001736613818256547282472460492608162137459645816862446374443182402403480981654229768433156763 : Int) * 1) * (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) = (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628 : Int) * 1 * 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH1)) = N3.frac (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628) (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628 : Int) * 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 = (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628 : Int) * 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P06LogY ^ 2) * q11EdgeS002G009082P06LogH1)) = q11EdgeS002G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 0 5 q11EdgeS002G009082P06LogH1 q11EdgeS002G009082P06LogH0 q11EdgeS002G009082P06LogH1_exact hBridge32
theorem q11EdgeS002G009082P06LogP0_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P06LogP0 := by
  have hBridge1 : q11EdgeS002G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P06LogP1_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P06LogP1 := by
  have hBridge1 : q11EdgeS002G009082P06LogP1 = N3.frac (73415455728924877681) (1190157383782390451397489) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (73415455728924877681 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP0 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73415455728924877681 : Int) * 1190157383782390451397489 = (73415455728924877681 : Int) * 1190157383782390451397489 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP0 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 0 q11EdgeS002G009082P06LogP0 q11EdgeS002G009082P06LogP1 q11EdgeS002G009082P06LogP0_exact hBridge19
theorem q11EdgeS002G009082P06LogP2_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P06LogP2 := by
  have hBridge1 : q11EdgeS002G009082P06LogP2 = N3.frac (5389829139885728642871397012260811937761) (1416474598171744233850983220460540597113075505121) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP1 = N3.frac (73415455728924877681) (1190157383782390451397489) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1416474598171744233850983220460540597113075505121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73415455728924877681 : Int) * (73415455728924877681 : Int) * (1416474598171744233850983220460540597113075505121 : Int) = (5389829139885728642871397012260811937761 : Int) * 1190157383782390451397489 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP1 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (5389829139885728642871397012260811937761) (1416474598171744233850983220460540597113075505121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1416474598171744233850983220460540597113075505121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1416474598171744233850983220460540597113075505121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5389829139885728642871397012260811937761 : Int) * 1416474598171744233850983220460540597113075505121 = (5389829139885728642871397012260811937761 : Int) * 1416474598171744233850983220460540597113075505121 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP1 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 1 q11EdgeS002G009082P06LogP1 q11EdgeS002G009082P06LogP2 q11EdgeS002G009082P06LogP1_exact hBridge19
theorem q11EdgeS002G009082P06LogP3_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P06LogP3 := by
  have hBridge1 : q11EdgeS002G009082P06LogP3 = N3.frac (395696762605749962835630307463359286855956695257181510012241) (1685827701954295902162094019772237724244103553052960722197551269026041169) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP2 = N3.frac (5389829139885728642871397012260811937761) (1416474598171744233850983220460540597113075505121) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (1416474598171744233850983220460540597113075505121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1685827701954295902162094019772237724244103553052960722197551269026041169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5389829139885728642871397012260811937761 : Int) * (73415455728924877681 : Int) * (1685827701954295902162094019772237724244103553052960722197551269026041169 : Int) = (395696762605749962835630307463359286855956695257181510012241 : Int) * 1416474598171744233850983220460540597113075505121 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP2 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (395696762605749962835630307463359286855956695257181510012241) (1685827701954295902162094019772237724244103553052960722197551269026041169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1685827701954295902162094019772237724244103553052960722197551269026041169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1685827701954295902162094019772237724244103553052960722197551269026041169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395696762605749962835630307463359286855956695257181510012241 : Int) * 1685827701954295902162094019772237724244103553052960722197551269026041169 = (395696762605749962835630307463359286855956695257181510012241 : Int) * 1685827701954295902162094019772237724244103553052960722197551269026041169 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP2 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 2 q11EdgeS002G009082P06LogP2 q11EdgeS002G009082P06LogP3 q11EdgeS002G009082P06LogP2_exact hBridge19
theorem q11EdgeS002G009082P06LogP4_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P06LogP4 := by
  have hBridge1 : q11EdgeS002G009082P06LogP4 = N3.frac (29050258157161333418974875721444535649271169803435947731709753607142647737693121) (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP3 = N3.frac (395696762605749962835630307463359286855956695257181510012241) (1685827701954295902162094019772237724244103553052960722197551269026041169) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (1685827701954295902162094019772237724244103553052960722197551269026041169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395696762605749962835630307463359286855956695257181510012241 : Int) * (73415455728924877681 : Int) * (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 : Int) = (29050258157161333418974875721444535649271169803435947731709753607142647737693121 : Int) * 1685827701954295902162094019772237724244103553052960722197551269026041169 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP3 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (29050258157161333418974875721444535649271169803435947731709753607142647737693121) (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29050258157161333418974875721444535649271169803435947731709753607142647737693121 : Int) * 2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 = (29050258157161333418974875721444535649271169803435947731709753607142647737693121 : Int) * 2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP3 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 3 q11EdgeS002G009082P06LogP3 q11EdgeS002G009082P06LogP4 q11EdgeS002G009082P06LogP3_exact hBridge19
theorem q11EdgeS002G009082P06LogP5_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P06LogP5 := by
  have hBridge1 : q11EdgeS002G009082P06LogP5 = N3.frac (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401) (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP4 = N3.frac (29050258157161333418974875721444535649271169803435947731709753607142647737693121) (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29050258157161333418974875721444535649271169803435947731709753607142647737693121 : Int) * (73415455728924877681 : Int) * (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 : Int) = (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401 : Int) * 2006400287265804293235274980074240445028750518058318207268300470877258269521789864332369297224641 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP4 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401) (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401 : Int) * 2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 = (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401 : Int) * 2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP4 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 4 q11EdgeS002G009082P06LogP4 q11EdgeS002G009082P06LogP5 q11EdgeS002G009082P06LogP4_exact hBridge19
theorem q11EdgeS002G009082P06LogP6_exact : (q11EdgeS002G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P06LogP6 := by
  have hBridge1 : q11EdgeS002G009082P06LogP6 = N3.frac (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081) (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561) := rfl
  have hBridge2 : q11EdgeS002G009082P06LogP5 = N3.frac (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401) (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449) := rfl
  have hBridge3 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hInt4 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge8 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge10 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge9.trans hBridge8
  have hInt11 : (2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2132737941650916675171043571267422651621098126272342031849018502861110286648564158701484598040132401 : Int) * (73415455728924877681 : Int) * (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 : Int) = (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081 : Int) * 2387932116712506289465003695217615477251270288155396824987856308435585345571202035412900923550605855412252059887616326449 * 1190157383782390451397489 := rfl
  have hBridge15 : (q11EdgeS002G009082P06LogP5 * (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081) (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081 : Int) * 2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 = (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081 : Int) * 2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 := rfl
  have hBridge19 : (q11EdgeS002G009082P06LogP5 * (q11EdgeS002G009082P06LogY ^ 2)) = q11EdgeS002G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06LogY ^ 2) 5 q11EdgeS002G009082P06LogP5 q11EdgeS002G009082P06LogP6 q11EdgeS002G009082P06LogP5_exact hBridge19
def q11EdgeS002G009082P06LogPositive : QI := ⟨((93106484369 : Rat) / 137438953472), ((372425937477 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P06LogPositive_exact : logPos q11EdgeS002G009082P06LogArgument q11EdgeS002G009082P06LogK = q11EdgeS002G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P06LogArgument q11EdgeS002G009082P06LogK q11EdgeS002G009082P06LogDown q11EdgeS002G009082P06LogUp q11EdgeS002G009082P06LogY q11EdgeS002G009082P06LogH0 q11EdgeS002G009082P06LogP6 q11EdgeS002G009082P06LogPositive
    q11EdgeS002G009082P06LogDown_exact q11EdgeS002G009082P06LogUp_exact q11EdgeS002G009082P06LogY_exact q11EdgeS002G009082P06LogH0_exact q11EdgeS002G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06LogDown = N3.frac (541187531929) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082P06LogUp = N3.frac (1082375063859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P06LogY = N3.frac (-8568281959) (1090943345817) := rfl
  have hBridge7 : q11EdgeS002G009082P06LogH0 = N3.frac (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628) (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865) := rfl
  have hBridge8 : q11EdgeS002G009082P06LogP6 = N3.frac (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081) (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (541187531929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541187531928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1090943345817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090943345816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8568281959 : Int) * 1 < (0 : Int) * 1090943345817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8568281958 rfl
  have hBridge16 : q11EdgeS002G009082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P06LogY) = N3.frac (8568281959) (1090943345817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8568281959) (1090943345817))
  have hInt18 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8568281959 : Int) * (919372769235563889440502965171783695355557317487110250080817286909837817690729646080341298749385657814698697286500718839628 : Int) * (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) = (-7877445112236952295084932160367399572765373853815241970811445051404890232935409868056643414636990394187030212980726363474116006671252 : Int) * 1090943345817 * 919353864934314921444026422658781958741739060939827777620324678747700358044912783633966855566983254333717043056732285682865 := rfl
  have hBridge22 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0) = N3.frac (-7877445112236952295084932160367399572765373853815241970811445051404890232935409868056643414636990394187030212980726363474116006671252) (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7877445112236952295084932160367399572765373853815241970811445051404890232935409868056643414636990394187030212980726363474116006671252 : Int) * (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) = (-15754890224473904590169864320734799145530747707630483941622890102809780465870819736113286829273980788374060425961452726948232013342504 : Int) * 1 * 1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) = N3.frac (-15754890224473904590169864320734799145530747707630483941622890102809780465870819736113286829273980788374060425961452726948232013342504) (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3100477397337860809069169857171072226213607116228175199819072862158999319083764017233829497721532289754764262758243357164019474679246697354059117795404865337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8568281959 : Int) * (156575927936671242118291519259998905585296869012969072235785392749908031957425327034917177756368760899166417727969842081 : Int) * (3100477397337860809069169857171072226213607116228175199819072862158999319083764017233829497721532289754764262758243357164019474679246697354059117795404865337 : Int) = (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 1090943345817 * 2842015040676502335541968450280325054216799449776239342063987126382554574205883193785487484135841183591235909472644172117727328965065064482886561 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) = N3.frac (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679) (3100477397337860809069169857171072226213607116228175199819072862158999319083764017233829497721532289754764262758243357164019474679246697354059117795404865337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1090943345817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8568281959 : Int) * (-8568281959 : Int) * (1190157383782390451397489 : Int) = (73415455728924877681 : Int) * 1090943345817 * 1090943345817 := rfl
  have hBridge37 : (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) = N3.frac (73415455728924877681) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P06LogY ^ 2) = (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogY) := pow_two q11EdgeS002G009082P06LogY
  have hBridge39 : (q11EdgeS002G009082P06LogY ^ 2) = N3.frac (73415455728924877681) (1190157383782390451397489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1190157383782390451397489 - (73415455728924877681 : Int) * 1) * (1190157383782390451397489 : Int) = (1190083968326661526519808 : Int) * 1 * 1190157383782390451397489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2)) = N3.frac (1190083968326661526519808) (1190157383782390451397489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3100477397337860809069169857171072226213607116228175199819072862158999319083764017233829497721532289754764262758243357164019474679246697354059117795404865337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1190157383782390451397489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3100286142833032724286984845791994918751632898974829163782997798904675729251957631754867592285028232429583963183317903882253511042889701616661296426793304064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1190083968326661526519808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 1190157383782390451397489 * (3100286142833032724286984845791994918751632898974829163782997798904675729251957631754867592285028232429583963183317903882253511042889701616661296426793304064 : Int) = (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 3100477397337860809069169857171072226213607116228175199819072862158999319083764017233829497721532289754764262758243357164019474679246697354059117795404865337 * (1190083968326661526519808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))) = N3.frac (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679) (3100286142833032724286984845791994918751632898974829163782997798904675729251957631754867592285028232429583963183317903882253511042889701616661296426793304064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3100286142833032724286984845791994918751632898974829163782997798904675729251957631754867592285028232429583963183317903882253511042889701616661296426793304064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * (1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 : Int) = (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 1 * 3100286142833032724286984845791994918751632898974829163782997798904675729251957631754867592285028232429583963183317903882253511042889701616661296426793304064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2)))) = N3.frac (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679) (1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G009082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G009082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G009082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1082375063859 : Int) * 549755813888 - (541187531929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082375063858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (541187531929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1082375063858 : Int) = (1 : Int) * 1099511627776 * (541187531929 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) / q11EdgeS002G009082P06LogDown) = N3.frac (1) (1082375063858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15754890224473904590169864320734799145530747707630483941622890102809780465870819736113286829273980788374060425961452726948232013342504 : Int) * 1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 - (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705) * (54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120 : Int) = (-852256467222401435363700598012276191108861417966048384478077496476559093908665660483040873388531813445550342875098099360664490990347217545757016122743552821 : Int) * 1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 * 1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) = N3.frac (-852256467222401435363700598012276191108861417966048384478077496476559093908665660483040873388531813445550342875098099360664490990347217545757016122743552821) (54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-852256467222401435363700598012276191108861417966048384478077496476559093908665660483040873388531813445550342875098099360664490990347217545757016122743552821 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120) * (5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000 : Int) = (3505177403675921229451743821412281464668879523149847683941739159267559138659276841556453907291069973452037840146229996346723622333854736686021620343051688243587710517058779 : Int) * 54255007499578072675022234801359911078153575732059510366202461480831825261909258555710182864987994067517719355708063317939436443250569778291572687468882821120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogK : Rat) * L2.lo)) = N3.frac (3505177403675921229451743821412281464668879523149847683941739159267559138659276841556453907291069973452037840146229996346723622333854736686021620343051688243587710517058779) (5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15754890224473904590169864320734799145530747707630483941622890102809780465870819736113286829273980788374060425961452726948232013342504 : Int) * 1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 + (1341586698553464298356278168378149653086243498423009038662847774894766389130002885722955817229090551363512235157221767598711316679 : Int) * 1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705) * (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) = (-284085489074133811787900168033735764122120177675525532669200593479838068099344318027898876918294858115116114089396964441441965181496918846744428070983795097 : Int) * 1002962981401231833334893706623524971007589662550855372228872439334871902200086004933594801260327504040036336026467368689710629686325705 * 1550143071416516362143492422895997459375816449487414581891498899452337864625978815877433796142514116214791981591658951941126755521444850808330648213396652032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) = N3.frac (-284085489074133811787900168033735764122120177675525532669200593479838068099344318027898876918294858115116114089396964441441965181496918846744428070983795097) (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082375063858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-284085489074133811787900168033735764122120177675525532669200593479838068099344318027898876918294858115116114089396964441441965181496918846744428070983795097 : Int) * 1082375063858 + (1 : Int) * 18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040) * (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) = (-284085489057425183601846555511893374456823660498441621809782994408618038993311760210497936934480712861768327569731455833886691721391293532974398916543480217 : Int) * 18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 * 1082375063858 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) / q11EdgeS002G009082P06LogDown)) = N3.frac (-284085489057425183601846555511893374456823660498441621809782994408618038993311760210497936934480712861768327569731455833886691721391293532974398916543480217) (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-284085489057425183601846555511893374456823660498441621809782994408618038993311760210497936934480712861768327569731455833886691721391293532974398916543480217 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040) * (1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000 : Int) = (1168392467893567202108648085015240307851783842084752091741428785186264209781736741875056616807410202606213755471630871213885715017487908808949512530794822453351778797112247 : Int) * 18085002499859357558340744933786637026051191910686503455400820493610608420636419518570060954995998022505906451902687772646478814416856592763857562489627607040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) / q11EdgeS002G009082P06LogDown)) + ((q11EdgeS002G009082P06LogK : Rat) * L2.hi)) = N3.frac (1168392467893567202108648085015240307851783842084752091741428785186264209781736741875056616807410202606213755471630871213885715017487908808949512530794822453351778797112247) (1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744851874952 : Int) * 5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000 ≤ (3505177403675921229451743821412281464668879523149847683941739159267559138659276841556453907291069973452037840146229996346723622333854736686021620343051688243587710517058779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390684241881072143684693980241612336273538400588288436492580453628223099990520530274487370043839895118020112130968116029325836524339030664006889854181984840372714161045504 rfl
  have hInt115 : (3505177403675921229451743821412281464668879523149847683941739159267559138659276841556453907291069973452037840146229996346723622333854736686021620343051688243587710517058779 : Int) * 1099511627776 < ((744851874952 : Int)+1) * 5174160718877608554365371208320609195533139775472594296093221805651838804427076201983469282625960737945339141436392146867698330235535600499303120371712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4783476476996536410680677228078996859259601374884305859600641352023615704436555671708981912582120842827319029305424030838372493711196569835296230517530015159627285838954495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogK : Rat) * L2.lo))) = N3.frac (744851874952) 1099511627776 := root129_rdn_cert (744851874952 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744851874954 : Int)-1) * 1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000 < (1168392467893567202108648085015240307851783842084752091741428785186264209781736741875056616807410202606213755471630871213885715017487908808949512530794822453351778797112247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157534493779443050702466772578154553306671369329415158039494716984511399619165599532164482658259702029571070402487803736424874230763859751546728581216132357969947154972671 rfl
  have hInt119 : (1168392467893567202108648085015240307851783842084752091741428785186264209781736741875056616807410202606213755471630871213885715017487908808949512530794822453351778797112247 : Int) * 1099511627776 ≤ (744851874954 : Int) * 1724720239625869518121790402773536398511046591824198098697740601883946268142358733994489760875320245981779713812130715622566110078511866833101040123904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1567185745846426467419323630195381845204375222494782940658245884899434868523193134462325278217060543952208643409642911886141235847748007081554311542687867642030052845027328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) / q11EdgeS002G009082P06LogDown)) + ((q11EdgeS002G009082P06LogK : Rat) * L2.hi))) = N3.frac (744851874954) 1099511627776 := root129_rup_cert (744851874954 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P06LogPositive.lo = N3.frac (93106484369) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G009082P06LogPositive.hi = N3.frac (372425937477) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744851874952 : Int) * 137438953472 = (93106484369 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogK : Rat) * L2.lo))) = q11EdgeS002G009082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744851874954 : Int) * 549755813888 = (372425937477 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P06LogY * q11EdgeS002G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P06LogY) * q11EdgeS002G009082P06LogP6) / ((1 : Rat) - (q11EdgeS002G009082P06LogY ^ 2))))) + ((q11EdgeS002G009082P06LogUp - q11EdgeS002G009082P06LogDown) / q11EdgeS002G009082P06LogDown)) + ((q11EdgeS002G009082P06LogK : Rat) * L2.hi))) = q11EdgeS002G009082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P06LogValue : QI := ⟨((93106484369 : Rat) / 137438953472), ((372425937477 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P06LogValue_exact : logI q11EdgeS002G009082P06LogArgument = q11EdgeS002G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P06LogArgument q11EdgeS002G009082P06LogK q11EdgeS002G009082P06LogPositive q11EdgeS002G009082P06LogValue q11EdgeS002G009082P06LogK_exact q11EdgeS002G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06LogArgument = N3.frac (194090462510802477351288044917758482314321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (194090462510802477351288044917758482314321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194090462510802477351288044917758482314320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P06LogPositive.lo = N3.frac (93106484369) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G009082P06LogPositive.hi = N3.frac (372425937477) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G009082P06LogValue.lo = N3.frac (93106484369) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G009082P06LogValue.hi = N3.frac (372425937477) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93106484369 : Int) * 137438953472 = (93106484369 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G009082P06LogPositive.lo = q11EdgeS002G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372425937477 : Int) * 549755813888 = (372425937477 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G009082P06LogPositive.hi = q11EdgeS002G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P06AtanMagnitude : Rat := ((437800914904267172361 : Rat) / 49201843662500000000)
def q11EdgeS002G009082P06AtanReduced : Rat := ((49201843662500000000 : Rat) / 437800914904267172361)
def q11EdgeS002G009082P06AtanRatio : Rat := ((49201843662500000000 : Rat) / 437800914904267172361)
def q11EdgeS002G009082P06AtanDown : Rat := ((61783789587 : Rat) / 549755813888)
def q11EdgeS002G009082P06AtanUp : Rat := ((123567579175 : Rat) / 1099511627776)
def q11EdgeS002G009082P06AtanIndex : Nat := 0
theorem q11EdgeS002G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P06AtanArgument = q11EdgeS002G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P06AtanArgument = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (437800914904267172361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437800914904267172361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P06AtanMagnitude = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (437800914904267172361 : Int) * 49201843662500000000 = (437800914904267172361 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082P06AtanArgument = q11EdgeS002G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P06AtanMagnitude = q11EdgeS002G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P06AtanMagnitude = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (437800914904267172361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388599071241767172360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (437800914904267172361 : Int) = (49201843662500000000 : Int) * 1 * (437800914904267172361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P06AtanMagnitude) = N3.frac (49201843662500000000) (437800914904267172361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P06AtanReduced = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hInt14 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 437800914904267172361 = (49201843662500000000 : Int) * 437800914904267172361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P06AtanMagnitude) = q11EdgeS002G009082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P06AtanIndex_exact : atIdx q11EdgeS002G009082P06AtanReduced = q11EdgeS002G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P06AtanReduced = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (437800914904267172361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437800914904267172360 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 437800914904267172361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44186165604267172360 rfl
  have hBridge13 : q11EdgeS002G009082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P06AtanIndex]
theorem q11EdgeS002G009082P06AtanRatio_exact : (q11EdgeS002G009082P06AtanReduced - (q11EdgeS002G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P06AtanReduced * ((q11EdgeS002G009082P06AtanIndex : Rat) / 4)) = q11EdgeS002G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P06AtanReduced = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 437800914904267172361) * (437800914904267172361 : Int) = (49201843662500000000 : Int) * 437800914904267172361 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P06AtanReduced - ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (437800914904267172361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 437800914904267172361 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P06AtanReduced * ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P06AtanReduced * ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (437800914904267172361 : Int) = (49201843662500000000 : Int) * 437800914904267172361 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P06AtanReduced - ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P06AtanReduced * ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (437800914904267172361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P06AtanRatio = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hInt35 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (437800914904267172361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 437800914904267172361 = (49201843662500000000 : Int) * 437800914904267172361 := rfl
  have hBridge38 : ((q11EdgeS002G009082P06AtanReduced - ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P06AtanReduced * ((q11EdgeS002G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P06AtanDown_exact : rdn q11EdgeS002G009082P06AtanRatio = q11EdgeS002G009082P06AtanDown := by
  have hBridge1 : q11EdgeS002G009082P06AtanRatio = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hInt2 : 0 < (437800914904267172361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123567579174 : Int) * 437800914904267172361 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52974118433027990186 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((123567579174 : Int)+1) * 437800914904267172361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384826796471239182174 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P06AtanRatio) = N3.frac (123567579174) 1099511627776 := root129_rdn_cert (123567579174 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123567579174 : Int) * 549755813888 = (61783789587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P06AtanRatio) = q11EdgeS002G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P06AtanUp_exact : rup q11EdgeS002G009082P06AtanRatio = q11EdgeS002G009082P06AtanUp := by
  have hBridge1 : q11EdgeS002G009082P06AtanRatio = N3.frac (49201843662500000000) (437800914904267172361) := rfl
  have hInt2 : 0 < (437800914904267172361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123567579175 : Int)-1) * 437800914904267172361 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52974118433027990185 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (123567579175 : Int) * 437800914904267172361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384826796471239182175 rfl
  have hBridge5 : (rup q11EdgeS002G009082P06AtanRatio) = N3.frac (123567579175) 1099511627776 := root129_rup_cert (123567579175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P06AtanUp = N3.frac (123567579175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123567579175 : Int) * 1099511627776 = (123567579175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P06AtanRatio) = q11EdgeS002G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P06AtanH0 : Rat := ((966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G009082P06AtanH1 : Rat := ((3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G009082P06AtanH2 : Rat := ((2106746856683623833840258947256472121358939639396020453323291228969429493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G009082P06AtanH3 : Rat := ((995013924502649464635647503650521425313589373815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G009082P06AtanH4 : Rat := ((3290190874038654023766863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P06AtanP1 : Rat := ((3817236655730689630569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G009082P06AtanP2 : Rat := ((14571295685854019508006697949611061699263761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G009082P06AtanP3 : Rat := ((55622084013532422906656570392337820974275091452630357904379510009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G009082P06AtanP4 : Rat := ((212322657964587960769576990888588023956764556942397324584467616417759493090649447865121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G009082P06AtanP5 : Rat := ((810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G009082P06AtanP6 : Rat := ((3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G009082P06AtanH6_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 6 0 = q11EdgeS002G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P06AtanH5_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 5 1 = q11EdgeS002G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3817236655730689630569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH6)) = q11EdgeS002G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 5 0 q11EdgeS002G009082P06AtanH6 q11EdgeS002G009082P06AtanH5 q11EdgeS002G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c60460560e68cec : q11EdgeS002G009082P06AtanH4 = N3.frac (3290190874038654023766863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanH4_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 4 2 = q11EdgeS002G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH4 = N3.frac (3290190874038654023766863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6c60460560e68cec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3817236655730689630569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3817236655730689630569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH5) = N3.frac (-3817236655730689630569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3817236655730689630569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290190874038654023766863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH5)) = N3.frac (3290190874038654023766863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290190874038654023766863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290190874038654023766863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH5)) = q11EdgeS002G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 4 1 q11EdgeS002G009082P06AtanH5 q11EdgeS002G009082P06AtanH4 q11EdgeS002G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f714ec98649c22a6 : q11EdgeS002G009082P06AtanH3 = N3.frac (995013924502649464635647503650521425313589373815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanH3_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 3 3 = q11EdgeS002G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH3 = N3.frac (995013924502649464635647503650521425313589373815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f714ec98649c22a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH4 = N3.frac (3290190874038654023766863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6c60460560e68cec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3817236655730689630569 : Int) * (3290190874038654023766863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1395493023192327375626545548846164385694892783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH4) = N3.frac (-1395493023192327375626545548846164385694892783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1395493023192327375626545548846164385694892783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995013924502649464635647503650521425313589373815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH4)) = N3.frac (995013924502649464635647503650521425313589373815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995013924502649464635647503650521425313589373815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995013924502649464635647503650521425313589373815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH4)) = q11EdgeS002G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 3 2 q11EdgeS002G009082P06AtanH4 q11EdgeS002G009082P06AtanH3 q11EdgeS002G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f784d8f5e30aa9f1 : q11EdgeS002G009082P06AtanH2 = N3.frac (2106746856683623833840258947256472121358939639396020453323291228969429493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanH2_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 2 4 = q11EdgeS002G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH2 = N3.frac (2106746856683623833840258947256472121358939639396020453323291228969429493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f784d8f5e30aa9f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH3 = N3.frac (995013924502649464635647503650521425313589373815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f714ec98649c22a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3817236655730689630569 : Int) * (995013924502649464635647503650521425313589373815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3798203625573962537929171664970343599200384806491721133353246392150735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH3) = N3.frac (-3798203625573962537929171664970343599200384806491721133353246392150735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3798203625573962537929171664970343599200384806491721133353246392150735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106746856683623833840258947256472121358939639396020453323291228969429493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH3)) = N3.frac (2106746856683623833840258947256472121358939639396020453323291228969429493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106746856683623833840258947256472121358939639396020453323291228969429493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106746856683623833840258947256472121358939639396020453323291228969429493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH3)) = q11EdgeS002G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 2 3 q11EdgeS002G009082P06AtanH3 q11EdgeS002G009082P06AtanH2 q11EdgeS002G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a260986c880e31a : q11EdgeS002G009082P06AtanH1 = N3.frac (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanH1_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 1 5 = q11EdgeS002G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH1 = N3.frac (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a260986c880e31a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH2 = N3.frac (2106746856683623833840258947256472121358939639396020453323291228969429493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f784d8f5e30aa9f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3817236655730689630569 : Int) * (2106746856683623833840258947256472121358939639396020453323291228969429493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8041951325678138719179224955820019318367081273884982674911232107789667711536536341834862971517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH2) = N3.frac (-8041951325678138719179224955820019318367081273884982674911232107789667711536536341834862971517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8041951325678138719179224955820019318367081273884982674911232107789667711536536341834862971517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH2)) = N3.frac (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH2)) = q11EdgeS002G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 1 4 q11EdgeS002G009082P06AtanH2 q11EdgeS002G009082P06AtanH1 q11EdgeS002G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0718d8c99f4a6585 : q11EdgeS002G009082P06AtanH0 = N3.frac (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanH0_exact : hsum (-q11EdgeS002G009082P06AtanDown ^ 2) 0 6 = q11EdgeS002G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge8 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (-3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P06AtanH0 = N3.frac (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0718d8c99f4a6585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P06AtanH1 = N3.frac (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a260986c880e31a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3817236655730689630569 : Int) * (3188198399263396762444350437926592926896622354253779881778434346690516131340181843157465737142409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4056702598470048877316450143797741931574425932814955049569935881395514934971683501950343900856202909922919031317566907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH1) = N3.frac (-4056702598470048877316450143797741931574425932814955049569935881395514934971683501950343900856202909922919031317566907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4056702598470048877316450143797741931574425932814955049569935881395514934971683501950343900856202909922919031317566907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH1)) = N3.frac (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P06AtanDown ^ 2)) * q11EdgeS002G009082P06AtanH1)) = q11EdgeS002G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P06AtanDown ^ 2) 0 5 q11EdgeS002G009082P06AtanH1 q11EdgeS002G009082P06AtanH0 q11EdgeS002G009082P06AtanH1_exact hBridge33
theorem q11EdgeS002G009082P06AtanP0_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c3e836d453a7ee9d : q11EdgeS002G009082P06AtanP1 = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP1_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP1 = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3e836d453a7ee9d
  have hBridge2 : q11EdgeS002G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP0 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3817236655730689630569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3817236655730689630569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP0 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 0 q11EdgeS002G009082P06AtanP0 q11EdgeS002G009082P06AtanP1 q11EdgeS002G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e29c3d3d86b2b568 : q11EdgeS002G009082P06AtanP2 = N3.frac (14571295685854019508006697949611061699263761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP2_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP2 = N3.frac (14571295685854019508006697949611061699263761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e29c3d3d86b2b568
  have hBridge2 : q11EdgeS002G009082P06AtanP1 = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c3e836d453a7ee9d
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3817236655730689630569 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14571295685854019508006697949611061699263761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP1 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (14571295685854019508006697949611061699263761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14571295685854019508006697949611061699263761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14571295685854019508006697949611061699263761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP1 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 1 q11EdgeS002G009082P06AtanP1 q11EdgeS002G009082P06AtanP2 q11EdgeS002G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f84d11ddac8db133 : q11EdgeS002G009082P06AtanP3 = N3.frac (55622084013532422906656570392337820974275091452630357904379510009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP3_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP3 = N3.frac (55622084013532422906656570392337820974275091452630357904379510009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f84d11ddac8db133
  have hBridge2 : q11EdgeS002G009082P06AtanP2 = N3.frac (14571295685854019508006697949611061699263761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e29c3d3d86b2b568
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14571295685854019508006697949611061699263761 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (55622084013532422906656570392337820974275091452630357904379510009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP2 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (55622084013532422906656570392337820974275091452630357904379510009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55622084013532422906656570392337820974275091452630357904379510009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (55622084013532422906656570392337820974275091452630357904379510009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP2 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 2 q11EdgeS002G009082P06AtanP2 q11EdgeS002G009082P06AtanP3 q11EdgeS002G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e29d3351e875ecc : q11EdgeS002G009082P06AtanP4 = N3.frac (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP4_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP4 = N3.frac (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e29d3351e875ecc
  have hBridge2 : q11EdgeS002G009082P06AtanP3 = N3.frac (55622084013532422906656570392337820974275091452630357904379510009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f84d11ddac8db133
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55622084013532422906656570392337820974275091452630357904379510009 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP3 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP3 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 3 q11EdgeS002G009082P06AtanP3 q11EdgeS002G009082P06AtanP4 q11EdgeS002G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4758a40bc02a0ecc : q11EdgeS002G009082P06AtanP5 = N3.frac (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP5_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP5 = N3.frac (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4758a40bc02a0ecc
  have hBridge2 : q11EdgeS002G009082P06AtanP4 = N3.frac (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e29d3351e875ecc
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212322657964587960769576990888588023956764556942397324584467616417759493090649447865121 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP4 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP4 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 4 q11EdgeS002G009082P06AtanP4 q11EdgeS002G009082P06AtanP5 q11EdgeS002G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee29a515a8bbdaec : q11EdgeS002G009082P06AtanP6 = N3.frac (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanP6_exact : (q11EdgeS002G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P06AtanP6 = N3.frac (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee29a515a8bbdaec
  have hBridge2 : q11EdgeS002G009082P06AtanP5 = N3.frac (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4758a40bc02a0ecc
  have hBridge3 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61783789587 : Int) * (61783789587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3817236655730689630569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P06AtanDown ^ 2) = (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanDown) := pow_two q11EdgeS002G009082P06AtanDown
  have hBridge10 : (q11EdgeS002G009082P06AtanDown ^ 2) = N3.frac (3817236655730689630569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (810485832824594820330904221003546502648564864228359806718515694364189954075682993323350730299104089230483849 : Int) * (3817236655730689630569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P06AtanP5 * (q11EdgeS002G009082P06AtanDown ^ 2)) = N3.frac (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P06AtanP5 * (q11EdgeS002G009082P06AtanDown ^ 2)) = q11EdgeS002G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P06AtanDown ^ 2) 5 q11EdgeS002G009082P06AtanP5 q11EdgeS002G009082P06AtanP6 q11EdgeS002G009082P06AtanP5_exact hBridge19
def q11EdgeS002G009082P06AtanSeries : QI := ⟨((18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Rat) / (385 * 2 ^ 507)), ((18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS002G009082P06AtanShifted : QI := ⟨((18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Rat) / (385 * 2 ^ 507)), ((18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS002G009082P06AtanPositive : QI := ⟨((4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Rat) / (7343292236328125 * 2 ^ 507)), ((4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS002G009082P06AtanValue : QI := ⟨((1604057566673 : Rat) / 1099511627776), ((1604057566675 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fa545cf7d8296cb : q11EdgeS002G009082P06AtanSeries.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e640256d2710bef : q11EdgeS002G009082P06AtanSeries.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanSeries_exact : atser q11EdgeS002G009082P06AtanRatio = q11EdgeS002G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P06AtanRatio q11EdgeS002G009082P06AtanDown q11EdgeS002G009082P06AtanUp q11EdgeS002G009082P06AtanH0 q11EdgeS002G009082P06AtanP6 q11EdgeS002G009082P06AtanSeries
    q11EdgeS002G009082P06AtanDown_exact q11EdgeS002G009082P06AtanUp_exact q11EdgeS002G009082P06AtanH0_exact q11EdgeS002G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06AtanDown = N3.frac (61783789587) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082P06AtanUp = N3.frac (123567579175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P06AtanH0 = N3.frac (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0718d8c99f4a6585
  have hBridge7 : q11EdgeS002G009082P06AtanP6 = N3.frac (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee29a515a8bbdaec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (61783789587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61783789587 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (61783789587 : Int) * (966808730080689918913239097923740902225590349691453650848676013599219069514719585963297176619508118479552394649842379333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (59733107150180023481927656134742096475011414172194522736197562801748101538415361098464111465010865551578931512987846107425509405471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) = N3.frac (59733107150180023481927656134742096475011414172194522736197562801748101538415361098464111465010865551578931512987846107425509405471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61783789587 : Int) * (3093816230008459127458278304753657930485960507336685185415687246143723288967462239160516557376554481754462413619784550118931180081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (191147690975688233960971880902187063445718456642881527261782901944743276846317285473661226499182654827759536361384931664821499855458109616547 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) = N3.frac (191147690975688233960971880902187063445718456642881527261782901944743276846317285473661226499182654827759536361384931664821499855458109616547) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (191147690975688233960971880902187063445718456642881527261782901944743276846317285473661226499182654827759536361384931664821499855458109616547 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14703668536591402612382452377091312572747573587913963635521761688057175142024406574897017423014050371366118181644994743447807681189085355119 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat)) = N3.frac (14703668536591402612382452377091312572747573587913963635521761688057175142024406574897017423014050371366118181644994743447807681189085355119) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((59733107150180023481927656134742096475011414172194522736197562801748101538415361098464111465010865551578931512987846107425509405471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (14703668536591402612382452377091312572747573587913963635521761688057175142024406574897017423014050371366118181644994743447807681189085355119 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) - ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat))) = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((59733107150180023481927656134742096475011414172194522736197562801748101538415361098464111465010865551578931512987846107425509405471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (14703668536591402612382452377091312572747573587913963635521761688057175142024406574897017423014050371366118181644994743447807681189085355119 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18053223879920623721306425652587464947929304872975678385765655187760732252608042485392953298480906856281359683240792719461793224141975676187304883079693039 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) + ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat))) = N3.frac (18053223879920623721306425652587464947929304872975678385765655187760732252608042485392953298480906856281359683240792719461793224141975676187304883079693039) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((123567579175 : Int) * 549755813888 - (61783789587 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G009082P06AtanUp - q11EdgeS002G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((18053223879920623721306425652587464947929304872975678385765655187760732252608042485392953298480906856281359683240792719461793224141975676187304883079693039 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) + ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P06AtanUp - q11EdgeS002G009082P06AtanDown)) = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P06AtanSeries.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa545cf7d8296cb
  have hBridge52 : q11EdgeS002G009082P06AtanSeries.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e640256d2710bef
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) - ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat))) = q11EdgeS002G009082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanH0) + ((q11EdgeS002G009082P06AtanDown * q11EdgeS002G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P06AtanUp - q11EdgeS002G009082P06AtanDown)) = q11EdgeS002G009082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_292481f46d12905a : q11EdgeS002G009082P06AtanShifted.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98cf3fa7a2b76a98 : q11EdgeS002G009082P06AtanShifted.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanShifted_exact : atanS q11EdgeS002G009082P06AtanReduced = q11EdgeS002G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P06AtanReduced q11EdgeS002G009082P06AtanRatio q11EdgeS002G009082P06AtanIndex q11EdgeS002G009082P06AtanSeries q11EdgeS002G009082P06AtanShifted
    q11EdgeS002G009082P06AtanIndex_exact q11EdgeS002G009082P06AtanRatio_exact q11EdgeS002G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06AtanSeries.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa545cf7d8296cb
  have hBridge5 : q11EdgeS002G009082P06AtanSeries.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e640256d2710bef
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P06AtanSeries.lo) = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P06AtanSeries.hi) = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P06AtanShifted.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292481f46d12905a
  have hBridge17 : q11EdgeS002G009082P06AtanShifted.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98cf3fa7a2b76a98
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P06AtanSeries.lo) = q11EdgeS002G009082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P06AtanSeries.hi) = q11EdgeS002G009082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3a7e00c9856f383 : q11EdgeS002G009082P06AtanPositive.lo = N3.frac (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_599d80a1fe041ad5 : q11EdgeS002G009082P06AtanPositive.hi = N3.frac (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P06AtanPositive_exact : atanP q11EdgeS002G009082P06AtanMagnitude = q11EdgeS002G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P06AtanMagnitude q11EdgeS002G009082P06AtanReduced q11EdgeS002G009082P06AtanShifted q11EdgeS002G009082P06AtanPositive
    q11EdgeS002G009082P06AtanReduced_exact q11EdgeS002G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06AtanMagnitude = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (437800914904267172361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388599071241767172360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P06AtanShifted.lo = N3.frac (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_292481f46d12905a
  have hBridge24 : q11EdgeS002G009082P06AtanShifted.hi = N3.frac (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98cf3fa7a2b76a98
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (18053223880067336757423571283578909641956449529678951125624787743068444097024029804661216209094471046916057487061170327919037065672096217036490184574190319 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P06AtanShifted.hi) = N3.frac (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (18053223879909301896533250272575930459598944562294662754102961435761380496108238460533594505418236152865638864454840808461926578189520864272789287356251409 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P06AtanShifted.lo) = N3.frac (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P06AtanPositive.lo = N3.frac (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3a7e00c9856f383
  have hBridge46 : q11EdgeS002G009082P06AtanPositive.hi = N3.frac (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_599d80a1fe041ad5
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P06AtanShifted.hi) = q11EdgeS002G009082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P06AtanShifted.lo) = q11EdgeS002G009082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P06AtanValue_exact : atanI q11EdgeS002G009082P06AtanArgument = q11EdgeS002G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P06AtanArgument q11EdgeS002G009082P06AtanMagnitude q11EdgeS002G009082P06AtanPositive q11EdgeS002G009082P06AtanValue
    q11EdgeS002G009082P06AtanMagnitude_exact q11EdgeS002G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06AtanArgument = N3.frac (437800914904267172361) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (437800914904267172361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437800914904267172361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P06AtanPositive.lo = N3.frac (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3a7e00c9856f383
  have hBridge10 : q11EdgeS002G009082P06AtanPositive.hi = N3.frac (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_599d80a1fe041ad5
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1604057566673 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1469300918726032250166434736521299030162723506966959343159781290522653833134437663269347115306687393391831204648414735741480633716889208163572314405468596087190284402688 rfl
  have hInt13 : (4488680948512013373374424144302918784110691919385539766034225922315865214747992397894191467512049666415119596838518294714017372311457091882138941273721362575410483801613 : Int) * 1099511627776 < ((1604057566673 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1607494452465409693083267493162845680783094822443636223127003808884112552646323331921226579872690293383294218664843631784272891112617325834307283060131403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P06AtanPositive.lo) = N3.frac (1604057566673) 1099511627776 := root129_rdn_cert (1604057566673 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1604057566675 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1706736810308036630147752826946620461752409334045663196642331167741381899986156183050831537833531813567621448684396209934914605081859892620944737137251001796497785225215 rfl
  have hInt17 : (4488680948515027649148366795227383744955280292735351487886108988635370424957733500822858709011194157694219182817129903291346797483339838659871256894732048893776346632691 : Int) * 1099511627776 ≤ (1604057566675 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1370058560883405313101949402737524249193408995364932369644453931665384485794604812139742157345845873207503974628862157590838919747646641376934860328348998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS002G009082P06AtanPositive.hi) = N3.frac (1604057566675) 1099511627776 := root129_rup_cert (1604057566675 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P06AtanValue.lo = N3.frac (1604057566673) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082P06AtanValue.hi = N3.frac (1604057566675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604057566673 : Int) * 1099511627776 = (1604057566673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P06AtanPositive.lo) = q11EdgeS002G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604057566675 : Int) * 1099511627776 = (1604057566675 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P06AtanPositive.hi) = q11EdgeS002G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P06 : EV := ⟨⟨((-762463594189 : Rat) / 1099511627776), ((-381231797093 : Rat) / 549755813888)⟩, ⟨((93106484369 : Rat) / 274877906944), ((372425937477 : Rat) / 1099511627776)⟩, ⟨((1604057566673 : Rat) / 1099511627776), ((1604057566675 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082P06AtU_exact : edge q11EdgeS002G009082P06U q11EdgeS002G009082Y = q11EdgeS002G009082P06 := by
  refine q11Edge082_exact q11EdgeS002G009082P06U q11EdgeS002G009082Y q11EdgeS002G009082P06LogArgument q11EdgeS002G009082P06AtanArgument q11EdgeS002G009082P06LogValue q11EdgeS002G009082P06AtanValue q11EdgeS002G009082P06
    q11EdgeS002G009082P06LogArgument_exact q11EdgeS002G009082P06AtanArgument_exact q11EdgeS002G009082P06LogValue_exact q11EdgeS002G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P06U = N3.frac (437800914904267172361) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (437800914904267172361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437800914904267172361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P06LogValue.lo = N3.frac (93106484369) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G009082P06LogValue.hi = N3.frac (372425937477) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93106484369 : Int) * (274877906944 : Int) = (93106484369 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) = N3.frac (93106484369) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (372425937477 : Int) * (1099511627776 : Int) = (372425937477 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) = N3.frac (372425937477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P06AtanValue.lo = N3.frac (1604057566673) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082P06AtanValue.hi = N3.frac (1604057566675) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93106484369 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181771422575 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-181771422575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3452215914867632951738446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (437800914904267172361 : Int) * (-181771422575 : Int) * (3452215914867632951738446643200 : Int) = (-3183187804271406554317267657983 : Int) * 313977208394829445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-3183187804271406554317267657983) (3452215914867632951738446643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1604057566673 : Int) * (2157634946792270594836529152 : Int) = (493266185131844476624140625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.lo) = N3.frac (493266185131844476624140625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3452215914867632951738446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3452215914867632951738446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3183187804271406554317267657983 : Int) * 2157634946792270594836529152 + (493266185131844476624140625 : Int) * 3452215914867632951738446643200) * (3452215914867632951738446643200 : Int) = (-2393961908060455391718642657983 : Int) * 3452215914867632951738446643200 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.lo)) = N3.frac (-2393961908060455391718642657983) (3452215914867632951738446643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((372425937477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727085690299 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-727085690299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (437800914904267172361 : Int) * (-727085690299 : Int) * (345221591486763295173844664320000 : Int) = (-318318780426702854516822498625939 : Int) * 313977208394829445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-318318780426702854516822498625939) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1604057566675 : Int) * (2157634946792270594836529152 : Int) = (493266185132459499669921875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.hi) = N3.frac (493266185132459499669921875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-318318780426702854516822498625939 : Int) * 2157634946792270594836529152 + (493266185132459499669921875 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (-239396190805509334569634998625939 : Int) * 345221591486763295173844664320000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.hi)) = N3.frac (-239396190805509334569634998625939) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3452215914867632951738446643200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-762463594189 : Int) * 3452215914867632951738446643200 ≤ (-2393961908060455391718642657983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1152099800906704345914505428992 rfl
  have hInt80 : (-2393961908060455391718642657983 : Int) * 1099511627776 < ((-762463594189 : Int)+1) * 3452215914867632951738446643200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2300116113960928605823941214207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.lo))) = N3.frac (-762463594189) 1099511627776 := root129_rdn_cert (-762463594189 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-762463594186 : Int)-1) * 345221591486763295173844664320000 < (-239396190805509334569634998625939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14329992135227991274005081358335 rfl
  have hInt84 : (-239396190805509334569634998625939 : Int) * 1099511627776 ≤ (-762463594186 : Int) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330891599351535303899839582961664 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.hi))) = N3.frac (-762463594186) 1099511627776 := root129_rup_cert (-762463594186 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P06.g.lo = N3.frac (-762463594189) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-762463594189 : Int) * 1099511627776 = (-762463594189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.lo))) = q11EdgeS002G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P06.g.hi = N3.frac (-381231797093) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-762463594186 : Int) * 549755813888 = (-381231797093 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P06AtanValue.hi))) = q11EdgeS002G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P06.l.lo = N3.frac (93106484369) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93106484369 : Int) * 274877906944 = (93106484369 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.lo) = q11EdgeS002G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P06.l.hi = N3.frac (372425937477) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (372425937477 : Int) * 1099511627776 = (372425937477 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P06LogValue.hi) = q11EdgeS002G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P06.a.lo = N3.frac (1604057566673) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1604057566673 : Int) * 1099511627776 = (1604057566673 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082P06AtanValue.lo = q11EdgeS002G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P06.a.hi = N3.frac (1604057566675) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1604057566675 : Int) * 1099511627776 = (1604057566675 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082P06AtanValue.hi = q11EdgeS002G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P06_exact : edge (q11EdgeS002G009082X - pinnedEdge 6) q11EdgeS002G009082Y = q11EdgeS002G009082P06 := by
  rw [q11EdgeS002G009082P06U_exact]
  exact q11EdgeS002G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
